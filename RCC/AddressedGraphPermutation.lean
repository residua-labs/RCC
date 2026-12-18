import MSTNF.Layers.Graph.FinitePermutation
import RCC.AddressedGraphClosure

/-!
# RCC addressed-graph finite permutation kernel

The finite permutation, local-bijection and byte-minimum kernel now lives in
`MSTNF.Graph.FinitePermutation`.  This module is the RCC compatibility seam:
it keeps the historical addressed-graph namespace while the proof and the
implementation are maintained once in the MST-NF layer.
-/

namespace Residua.RCC.Addressing.AddressedGraph

export MSTNF.Graph.FinitePermutation
  (GraphBytes IsPermutation NoDuplicates range insertEverywhere permutations
    insert_everywhere_sound insert_everywhere_complete_at_prefix
    insert_everywhere_complete permutations_sound permutations_complete
    insert_everywhere_source_unique insert_everywhere_no_duplicates
    permutations_no_duplicates_of_no_duplicates range_no_duplicates
    permutations_range_no_duplicates permutations_range_complete
    permutations_range_sound
    PermutationWitness PermutationWitness.mk PermutationWitness.mk.injEq
    PermutationWitness.values PermutationWitness.permutesRange
    permutationWitnesses attach_no_duplicates permutation_witness_ext
    permutation_witnesses_complete permutation_witnesses_no_duplicates
    permutation_witnesses_nonempty
    indexOfMember get_indexOfMember get_mem_compat indexOfMember_get
    permutation_length_eq permutationForward inversePermutation
    LocalBijection LocalBijection.mk LocalBijection.mk.injEq
    LocalBijection.forward LocalBijection.inverse
    LocalBijection.leftInverse LocalBijection.rightInverse permutationBijection
    compareGraphBytes GraphBytesLess GraphBytesLess.nilCons
    GraphBytesLess.headLt GraphBytesLess.tail
    compare_graph_bytes_lt_iff graph_bytes_less_transitive
    compare_graph_bytes_reverse_lt compare_graph_bytes_lt_transitive
    compare_graph_bytes_trichotomy compare_graph_bytes_swap
    compare_graph_bytes_self compare_graph_bytes_eq_iff
    compare_graph_bytes_le_transitive minGraphBytes min_graph_bytes_choice
    min_graph_bytes_le_left min_graph_bytes_le_right minimumGraphBytesFrom
    lexicographicMinimum minimum_graph_bytes_from_mem
    minimum_graph_bytes_from_lower_bound lexicographic_minimum_mem
    lexicographic_minimum_lower_bound graphBytesLowerBound minimizerCount
    minimizer_count_permutation_witness_cast
    CandidateEncodingBijection CandidateEncodingBijection.mk
    CandidateEncodingBijection.mk.injEq
    CandidateEncodingBijection.leftNoDuplicates
    CandidateEncodingBijection.rightNoDuplicates
    CandidateEncodingBijection.forward CandidateEncodingBijection.inverse
    CandidateEncodingBijection.forwardMember
    CandidateEncodingBijection.inverseMember
    CandidateEncodingBijection.leftInverse
    CandidateEncodingBijection.rightInverse
    CandidateEncodingBijection.encodingPreserved
    no_duplicates_mem_iff_permutation mapped_forward_no_duplicates
    mapped_forward_membership candidate_encoding_lists_permutation
    graph_bytes_lower_bound_permutation
    minimizer_count_preserved_by_candidate_bijection)

end Residua.RCC.Addressing.AddressedGraph
