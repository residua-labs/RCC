import Lean
import RCC
import RCCTests

open Lean

/-- The statement q used here is the same Hfull shape as MST-NF's claims
registry: theorem type expression, universe parameters positional, metadata
erased, binder names and binder infos ignored, de Bruijn indices retained. -/
abbrev H2 := UInt64 × UInt64

def mix2 (h : H2) (x : UInt64) : H2 :=
  let t := (h.2 ^^^ x) * 0xff51afd7ed558ccd
  (mixHash h.1 x, t ^^^ (t >>> 33))

def comb (tag : UInt64) (xs : List H2) : H2 :=
  xs.foldl (fun acc h => mix2 (mix2 acc h.1) h.2) (tag * 0x9e3779b97f4a7c15 + 1, tag + 0x1234567)

def levelH : Level → H2
  | .zero => comb 21 []
  | .succ l => comb 22 [levelH l]
  | .max a b => comb 23 [levelH a, levelH b]
  | .imax a b => comb 24 [levelH a, levelH b]
  | .param n => comb 25 [(hash n, 0)]
  | .mvar _ => comb 26 []

structure HSt where
  cache : Std.HashMap Expr H2 := {}
  occ : Std.HashMap FVarId Nat := {}
abbrev HM := StateM HSt

partial def hashE (pos : Std.HashMap FVarId Nat) (e : Expr) : HM H2 := do
  if let some h := (← get).cache[e]? then return h
  let h ← match e with
    | .bvar i => pure (comb 1 [((i : Nat).toUInt64, 0)])
    | .fvar id =>
      match pos[id]? with
      | some k => pure (comb 2 [(k.toUInt64, 0)])
      | none =>
        let s ← get
        match s.occ[id]? with
        | some k => pure (comb 3 [(k.toUInt64, 0)])
        | none =>
          let k := s.occ.size
          modify fun s => { s with occ := s.occ.insert id k }
          pure (comb 3 [(k.toUInt64, 0)])
    | .mvar _ => pure (comb 4 [])
    | .sort l => pure (comb 5 [levelH l])
    | .const n ls => pure (comb 6 ((hash n, 0) :: ls.map levelH))
    | .app f a => do
      let hf ← hashE pos f
      let ha ← hashE pos a
      pure (comb 7 [hf, ha])
    | .lam _ t b _ => do
      let ht ← hashE pos t
      let hb ← hashE pos b
      pure (comb 8 [ht, hb])
    | .forallE _ t b _ => do
      let ht ← hashE pos t
      let hb ← hashE pos b
      pure (comb 9 [ht, hb])
    | .letE _ t v b _ => do
      let ht ← hashE pos t
      let hv ← hashE pos v
      let hb ← hashE pos b
      pure (comb 10 [ht, hv, hb])
    | .lit (.natVal n) => pure (comb 11 [(hash n, 0)])
    | .lit (.strVal s) => pure (comb 12 [(hash s, 0)])
    | .mdata _ b => hashE pos b
    | .proj s i b => do
      let hb ← hashE pos b
      pure (comb 13 [(hash s, i.toUInt64), hb])
  modify fun s => { s with cache := s.cache.insert e h }
  return h

def hexH (h : H2) : String :=
  let p (x : UInt64) : String :=
    let s := (Nat.toDigits 16 x.toNat).asString
    "".pushn '0' (16 - s.length) ++ s
  p h.1 ++ p h.2

def hashFresh (pos : Std.HashMap FVarId Nat) (e : Expr) : H2 := (hashE pos e |>.run {}).1

def posInst (lps : List Name) (e : Expr) : Expr :=
  e.instantiateLevelParams lps (lps.mapIdx fun i _ => mkLevelParam (Name.mkSimple s!"_u{i}"))

def stmtHash (ci : ConstantInfo) : String :=
  hexH (hashFresh {} (posInst ci.levelParams ci.type))

private def collapseWhitespace (s : String) : String := Id.run do
  let mut out := ""
  let mut pendingSpace := false
  for c in s.toList do
    if c.isWhitespace then
      pendingSpace := out != ""
    else
      if pendingSpace then
        out := out.push ' '
        pendingSpace := false
      out := out.push c
  return out

private def moduleSourcePath (moduleName : Name) : String :=
  "/".intercalate (moduleName.toString.splitOn ".") ++ ".lean"

private def ppStatement (env : Environment) (e : Expr) : IO String := do
  let opts := (default : Options).setNat `pp.maxSteps 1000000
  let fmt ← PrettyPrinter.ppExprLegacy env {} {} opts e
  return collapseWhitespace (fmt.pretty 1000000)

private def productionGraphModule (moduleName : Name) : Bool :=
  moduleName.toString.startsWith "RCC.AddressedGraph"

private def testGraphModule (moduleName : Name) : Bool :=
  moduleName.toString.startsWith "RCCTests.AddressedGraph"

private def graphModule (moduleName : Name) : Bool :=
  productionGraphModule moduleName || testGraphModule moduleName

private def graphConstant? (env : Environment) (type : Expr) : Option Name :=
  type.getUsedConstants.find? fun constant =>
    match env.getModuleIdxFor? constant with
    | some idx => graphModule env.header.moduleNames[idx.toNat]!
    | none => false

structure CensusRow where
  name : String
  module : String
  sourceFile : String
  line : String
  surface : String
  statementQ : String
  criterion : String
  statement : String

def rowTsv (row : CensusRow) : String :=
  String.intercalate "\t"
    [row.name, row.module, row.sourceFile, row.line, row.surface,
      row.statementQ, row.criterion, row.statement]

/-- Freezes the RCC graph-theorem denominator.  An authored theorem (a theorem
constant with a positive source line) is graph-related when either its
declaring module is `RCC.AddressedGraph*` or `RCCTests.AddressedGraph*`, or its
full statement mentions a constant declared in one of those modules.  The
second clause keeps users of the graph surface inside the denominator; the
first keeps general lemmas proved inside the graph modules inside it as well.
Constructor-, equation-, schema- and instance-generated proof constants have
line zero and are implementation evidence rather than authored theorem rows.
The criterion is deliberately syntactic so reruns are deterministic. -/
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `RCC }, { module := `RCCTests }] {} 0
  let mut rows : Array CensusRow := #[]
  let mut productionTheorems := 0
  let mut testTheorems := 0
  for (n, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let moduleName := env.header.moduleNames[idx.toNat]!
    let production := (`RCC).isPrefixOf moduleName
    let test := (`RCCTests).isPrefixOf moduleName
    unless production || test do continue
    unless ci matches .thmInfo _ do continue
    if n.isInternal then continue
    if production then productionTheorems := productionTheorems + 1
    if test then testTheorems := testTheorems + 1
    let direct := graphModule moduleName
    let used := graphConstant? env ci.type
    unless direct || used.isSome do continue
    let line := match Lean.declRangeExt.find? env n with
      | some ranges => toString ranges.range.pos.line
      | none => "0"
    if line == "0" then continue
    let surface := if production then "production" else "test"
    let criterion :=
      if direct then "declaring-module" else s!"statement-constant:{used.get!}"
    rows := rows.push
      { name := toString n
        module := toString moduleName
        sourceFile := moduleSourcePath moduleName
        line
        surface
        statementQ := stmtHash ci
        criterion
        statement := ← ppStatement env ci.type }
  rows := rows.qsort (fun left right => left.name < right.name)
  IO.FS.createDirAll "census"
  let header := "theorem\tmodule\tsource_file\tline\tsurface\tstatement_q\tcriterion\tstatement"
  IO.FS.writeFile "census/GRAPH-CENSUS.tsv"
    (String.intercalate "\n" ((header :: rows.toList.map rowTsv) ++ [""]))
  IO.FS.writeFile "census/COUNTS.txt"
    s!"scanned_production_theorems={productionTheorems}\nscanned_test_theorems={testTheorems}\ngraph_related_authored_theorems={rows.size}\ncriterion=positive-source-line theorem AND (declaring-module RCC/RCCTests.AddressedGraph* OR statement-constant declared there)\n"
  IO.println s!"graph_related_theorems={rows.size} production={productionTheorems} tests={testTheorems}"
