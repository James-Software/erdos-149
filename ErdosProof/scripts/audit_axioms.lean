/-
  Reproducible axiom audit for all 62 top-level theorems in `ErdosProof`.
  Run from `ErdosProof/`: `lake env lean scripts/audit_axioms.lean`
-/
import ErdosProof

-- 1. FourCutGluing.lean (10 theorems)
#print axioms ErdosProof.hall_gluing_perm
#print axioms ErdosProof.hall_gluing_perm_sharp
#print axioms ErdosProof.sharpness_k18
#print axioms ErdosProof.LooplessMultigraph.contractCompl_maxDegreeLe
#print axioms ErdosProof.LooplessMultigraph.contractCompl_size_lt
#print axioms ErdosProof.gluing_strong_coloring_general
#print axioms ErdosProof.gluing_strong_coloring_Delta
#print axioms ErdosProof.gluing_strong_coloring_19
#print axioms ErdosProof.minimal_counterexample_no_nontrivial_cut
#print axioms ErdosProof.minimal_counterexample_no_nontrivial_4cut_19

-- 2. StructuralReductions.lean (15 theorems)
#print axioms ErdosProof.parallel_edge_reduction_general
#print axioms ErdosProof.parallel_edge_reduction_18
#print axioms ErdosProof.minimal_counterexample_simple_18
#print axioms ErdosProof.deg_le_two_reduction
#print axioms ErdosProof.deg_three_extension_20
#print axioms ErdosProof.deg_three_adj_deg_le_three_20
#print axioms ErdosProof.deg_three_dist2_deg_le_three_20
#print axioms ErdosProof.deg_three_in_triangle_20
#print axioms ErdosProof.deg_three_in_four_cycle_20
#print axioms ErdosProof.exists_simple_noncolorable_subgraph_general
#print axioms ErdosProof.minimal_simple_counterexample_no_nontrivial_4cut_19
#print axioms ErdosProof.subgraph_density_of_cut_ge_five
#print axioms ErdosProof.minimal_counterexample_min_deg_three
#print axioms ErdosProof.minimal_counterexample_no_adj_deg_three_20
#print axioms ErdosProof.minimal_counterexample_no_dist2_deg_three_20

-- 3. ImprovedGluing.lean (9 theorems)
#print axioms ErdosProof.hall_gluing_perm_or_extremal
#print axioms ErdosProof.gluing_strong_coloring_extremal
#print axioms ErdosProof.gluing_strong_coloring_non_matching
#print axioms ErdosProof.gluing_strong_coloring_non_induced_matching
#print axioms ErdosProof.gluing_strong_coloring_deg_drop
#print axioms ErdosProof.gluing_strong_coloring_bilateral_common_neighbor
#print axioms ErdosProof.gluing_strong_coloring_18_non_induced_matching
#print axioms ErdosProof.gluing_strong_coloring_cubic_10
#print axioms ErdosProof.methodological_sharpness

-- 4. DenseSubgraphs.lean (3 theorems)
#print axioms ErdosProof.diamond_reduction_19
#print axioms ErdosProof.k4_reduction_19
#print axioms ErdosProof.k33_reduction_20

-- 5. K24K23.lean (8 theorems)
#print axioms ErdosProof.k24_reduction_20
#print axioms ErdosProof.k23_case1_reduction_20
#print axioms ErdosProof.k23_case2_reduction_20
#print axioms ErdosProof.minimal_counterexample_no_diamond_19
#print axioms ErdosProof.minimal_counterexample_no_k4_19
#print axioms ErdosProof.minimal_counterexample_no_k33_20
#print axioms ErdosProof.minimal_counterexample_no_k24_20
#print axioms ErdosProof.minimal_counterexample_no_k23_20

-- 6. ShortCycleReductions.lean (4 theorems)
#print axioms ErdosProof.deg_three_nbr_in_triangle_20
#print axioms ErdosProof.minimal_counterexample_no_tri_at_deg3_neighbor_20
#print axioms ErdosProof.bowtie_reduction_20
#print axioms ErdosProof.minimal_counterexample_no_bowtie_20

-- 7. HouseDumbbellC3C4.lean (6 theorems)
#print axioms ErdosProof.house_reduction_20
#print axioms ErdosProof.minimal_counterexample_no_house_20
#print axioms ErdosProof.dumbbell_reduction_20
#print axioms ErdosProof.minimal_counterexample_no_dumbbell_20
#print axioms ErdosProof.c3_c4_vertex_reduction_20
#print axioms ErdosProof.minimal_counterexample_no_c3_c4_vertex_20

-- 8. StructuralBounds.lean (7 theorems)
#print axioms ErdosProof.closed_tri_edge_nbhd_edges_le_seven
#print axioms ErdosProof.closed_edge_nbhd_edges_le_ten
#print axioms ErdosProof.minimal_counterexample_closed_edge_nbhd_le_ten
#print axioms ErdosProof.minimal_counterexample_closed_tri_edge_nbhd_le_seven
#print axioms ErdosProof.triangle_edge_conflict_deg_le_twenty
#print axioms ErdosProof.minimal_counterexample_triangle_card_ge_15
#print axioms ErdosProof.strong_clique_matching_le_seven
