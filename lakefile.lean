import Lake
open Lake DSL

package «RCC» where

require MSTNF from git "https://github.com/residua-labs/MST-NF" @ "cfc9887fbbff8bad1a173a7a2a7593f908103fe1"

@[default_target]
lean_lib «RCC» where
  roots := #[`RCC]
  globs := #[.andSubmodules `RCC]

@[default_target]
lean_lib «RCCTests» where
  roots := #[`RCCTests]
  globs := #[.andSubmodules `RCCTests]
