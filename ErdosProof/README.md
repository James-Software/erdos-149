# ErdosProof (Lean 4 Formal Verification Package)

This Lean 4 + Mathlib package formally verifies all 45 top-level theorems reported in the companion research note [`note/strong_edge_coloring_gluing.pdf`](../note/strong_edge_coloring_gluing.pdf) on strong edge-coloring cut-gluing bounds and structural reductions for $\Delta(G) \le 4$.

## Modules

| Module | Theorems | Contents |
| :--- | :---: | :--- |
| `ErdosProof/FourCutGluing.lean` | 10 | Classical Hall/Frobenius–König avoiding-permutation lemma (`hall_gluing_perm`), combinatorial sharpness (`hall_gluing_perm_sharp`, `sharpness_k18`), cut-contraction lemmas, general strong edge-coloring gluing bound $k \ge \Delta t + \Delta - 1$ (`gluing_strong_coloring_general`), and $\Delta \le 4, k \ge 19$ essential $5$-edge-connectivity (`minimal_counterexample_no_nontrivial_4cut_19`). |
| `ErdosProof/StructuralReductions.lean` | 15 | Parallel-edge reduction ($k \ge 2\Delta^2 - 4\Delta + 2$), simple non-colorable spanning subgraph lemma (`exists_simple_noncolorable_subgraph_general`), pure simple-graph essential $5$-edge-connectivity (`minimal_simple_counterexample_no_nontrivial_4cut_19`), subgraph density bound $|E(G[S])| \le 2|S|-3$ (`subgraph_density_of_cut_ge_five`), $\delta(G) \ge 3$ ($k \ge 17$), and degree-$3$ structural reductions at $k = 20$ (no adjacent/distance-$2$ degree-$3$ vertices; no degree-$3$ vertex in $C_3$ or $C_4$). |
| `ErdosProof/ImprovedGluing.lean` | 9 | Exact extremal characterization at $M = d(t+1)-1$ (`hall_gluing_perm_or_extremal`), master gluing dichotomy at $k \ge \Delta t + \Delta - 2$ (`gluing_strong_coloring_extremal`), non-matching / non-induced-matching (simple, $\Delta \ge 3$) / degree-drop / bilateral-common-neighbor corollaries, $\Delta = 4, k \ge 18$ and $\Delta = 3, k \ge 10$ specializations, and formalized methodological sharpness (`methodological_sharpness`). |
| `ErdosProof/DenseSubgraphs.lean` | 3 | Reusable induced-subgraph deletion and greedy/Hall extension API; unconditional $K_4^-$ (`diamond_reduction_19`) and $K_4$ (`k4_reduction_19`) reductions for all $k \ge 19$; unconditional induced $K_{3,3}$ reduction at $k = 20$ (`k33_reduction_20`). |
| `ErdosProof/K24K23.lean` | 8 | Unconditional induced $K_{2,4}$ reduction (`k24_reduction_20`), induced $K_{2,3}$ Cases 1 and 2 (`k23_case1_reduction_20`, `k23_case2_reduction_20`), and minimal-counterexample wrappers for $K_4^-$, $K_4$, $K_{3,3}$, $K_{2,4}$, and completely unconditional $K_{2,3}$ (`minimal_counterexample_no_k23_20`). |

## Reproducing the Formal Verification

Requires [`elan`](https://github.com/leanprover/elan) (which automatically installs the exact toolchain pinned in `lean-toolchain`: `leanprover/lean4:v4.37.0-rc1`).

```bash
cd ErdosProof
lake exe cache get   # Optional: downloads prebuilt Mathlib oleans
lake build           # Compiles all 5 modules (0 errors, 0 sorry)
lake env lean scripts/audit_axioms.lean   # Runs #print axioms on all 45 theorems
```

Every theorem depends exclusively on the three standard Lean 4 / Mathlib axioms `[propext, Classical.choice, Quot.sound]`, with zero `sorry`, `admit`, custom `axiom`, `native_decide`, or `unsafe` declarations.
