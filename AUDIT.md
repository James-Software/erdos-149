# Independent Formal Verification Audit (`AUDIT.md`)

**Project audited:** `ErdosProof` (cross-checked against `note/strong_edge_coloring_gluing.tex`, `THEOREMS.md`, `proof/`, and `search/`)  
**Audit date:** 2026-11-28  
**Lean toolchain:** `leanprover/lean4:v4.37.0-rc1`  
**Mathlib revision:** `v4.37.0-rc1`

---

## Executive Audit Verdict

1. **Formal Verification Integrity: PASS (Clean, Complete, Axiom-Safe).**  
   All **62 top-level theorems** across the **8 Lean 4 modules** (expanded from the original 45 theorems across 5 modules) built cleanly from source via `lake build` with exit code `0`, zero errors, zero `sorry`/`admit`, zero custom axioms, and zero `native_decide`/`unsafe`/`implemented_by`/`extern`/`partial`/`opaque`/`postulate` escape hatches. Running `lake env lean scripts/audit_axioms.lean` confirms that every single one of the 62 exported theorems depends strictly on Lean 4's three standard axioms: `[propext, Classical.choice, Quot.sound]`.
2. **Definition Fidelity: PASS (Mathematically Faithful).**  
   The formalization of finite loopless undirected multigraphs (`LooplessMultigraph`), edge conflicts ($d_{L(G)}(e_1, e_2) \le 2$), strong edge-colorings, edge cuts, cut contractions (`G / Sᶜ` preserving parallel edges and deleting loops), parallel edges, simplicity (`IsSimple`), edge deletion, vertex deletion, and vertex-deletion-with-added-edge matches standard graph-theoretic definitions without hidden weakenings or vacuity.
3. **Previous Audit Gaps Resolved in Final Release:**
   - **Dense-subgraph reductions now formally verified:** Previously unformalized reductions for $K_4^-, K_4$ (now proved for all $k \ge 19$), induced $K_{3,3}$, induced $K_{2,4}$, and unconditional induced $K_{2,3}$ (at $k = 20$) are now 100% machine-checked in [`DenseSubgraphs.lean`](ErdosProof/ErdosProof/DenseSubgraphs.lean) and [`K24K23.lean`](ErdosProof/ErdosProof/K24K23.lean).
   - **Pure simple-graph essential 5-edge-connectivity at $\Delta \le 4, k \ge 19$:** Previously noted as a multigraph-minimality caveat, [`minimal_simple_counterexample_no_nontrivial_4cut_19`](ErdosProof/ErdosProof/StructuralReductions.lean) now combines `gluing_strong_coloring_19` with `exists_simple_noncolorable_subgraph_general` ($k \ge 18 < 19$) to prove essential 5-edge-connectivity directly for minimal *simple-graph* counterexamples at $\Delta \le 4, k \ge 19$.
   - **Methodological sharpness formalized:** The explicit simple-graph family $G_{\Delta,t}$ (`starMatchGraph`) demonstrating failure of fixed-coloring permutation gluing at $k = \Delta t + \Delta - 2$ is now formally verified in [`ImprovedGluing.lean`](ErdosProof/ErdosProof/ImprovedGluing.lean) (`methodological_sharpness`).
   - **Minimal-counterexample wrappers added:** Explicit minimal-counterexample wrappers are now verified for $\delta(G) \ge 3$, degree-3 spacing, $K_4^-, K_4, K_{3,3}, K_{2,4},$ and unconditional $K_{2,3}$.
   - **Cleanliness:** Obsolete draft `proof/FourCutGluing.lean` and Lake boilerplate `ErdosProof/ErdosProof/Basic.lean` have been removed, and the Mathlib-internal linter option `weak.linter.mathlibStandardSet` was removed from `ErdosProof/lakefile.toml` while retaining `relaxedAutoImplicit = false`.
4. **Remaining Caveats & Scope Boundaries (Explicitly Documented):**
   - **Multigraph vs. simple-graph minimality for $\Delta \ge 5$:** Because `parallel_edge_reduction_general` requires $k \ge 2\Delta^2 - 4\Delta + 2 > \Delta^2 + \Delta - 1$ for every $\Delta \ge 5$ (e.g., $32 > 29$ at $\Delta = 5$), `minimal_counterexample_no_nontrivial_cut` for $\Delta \ge 5$ still requires minimality over *loopless multigraphs* (or $k \ge 2\Delta^2 - 4\Delta + 2$).
   - **Graph-theoretic sharpness remains open:** Formalized sharpness covers **combinatorial sharpness** (`hall_gluing_perm_sharp`, `sharpness_k18`) and **methodological sharpness** (`methodological_sharpness`), not graph-theoretic sharpness $k^*(\Delta, t)$ when recoloring the contractions is allowed.
   - **Computational results are not Lean-kernel verified:** The exhaustive C++20 verification of connected $4$-regular simple graphs on $5 \le n \le 11$ vertices (`search/exhaustive_n11.cpp`, yielding $|V(G)| \ge 12$ for any minimal counterexample) and the Python test scripts in `proof/` are reproducible empirical computations, not formal Lean proofs.

---

## 1. Independent Compilation and Axiom Audit

### 1.1 Module Summary

| Module | Lines | Top-Level Theorems | Mathematical Content |
| :--- | ---: | ---: | :--- |
| [`ErdosProof/ErdosProof.lean`](ErdosProof/ErdosProof.lean) | 8 | — | Root module importing all 8 submodules |
| [`FourCutGluing.lean`](ErdosProof/ErdosProof/FourCutGluing.lean) | 1,248 | 10 | `LooplessMultigraph`, `hall_gluing_perm`, combinatorial sharpness, $k \ge \Delta t + \Delta - 1$ gluing, essential 5-EC |
| [`ImprovedGluing.lean`](ErdosProof/ErdosProof/ImprovedGluing.lean) | 1,654 | 9 | Extremal Hall characterization, $k \ge \Delta t + \Delta - 2$ dichotomy, cubic $k = 10$, $\Delta = 4$ $k = 18$, formalized methodological sharpness $G_{\Delta,t}$ |
| [`StructuralReductions.lean`](ErdosProof/ErdosProof/StructuralReductions.lean) | 1,300 | 15 | Parallel-edge reduction, pure simple-graph essential 5-EC, subgraph density $|E(G[S])| \le 2|S| - 3$, $\delta \ge 3$, degree-3 spacing & short-cycle reductions |
| [`DenseSubgraphs.lean`](ErdosProof/ErdosProof/DenseSubgraphs.lean) | 1,713 | 3 | Unconditional $K_4^-$ & $K_4$ ($k \ge 19$) and induced $K_{3,3}$ ($k = 20$) reductions |
| [`K24K23.lean`](ErdosProof/ErdosProof/K24K23.lean) | 3,885 | 8 | Unconditional induced $K_{2,4}$ & $K_{2,3}$ ($k = 20$) reductions + all dense-subgraph minimal-counterexample wrappers |
| [`ShortCycleReductions.lean`](ErdosProof/ErdosProof/ShortCycleReductions.lean) | 1,383 | 4 | General conflict-cover API, degree-3 neighbor triangle exclusion, unconditional bowtie reduction ($k = 20$) |
| [`HouseDumbbellC3C4.lean`](ErdosProof/ErdosProof/HouseDumbbellC3C4.lean) | 2,528 | 6 | Unconditional house (chorded $C_5$), dumbbell, and $C_3 + C_4$ vertex-sharing reductions ($k = 20$) |
| [`StructuralBounds.lean`](ErdosProof/ErdosProof/StructuralBounds.lean) | 964 | 7 | Closed edge-neighborhood sparsity ($\le 10$, $\le 7$ on triangles), triangle conflict degree ($\le 20$), unconditional triangle $|V(G)| \ge 15$, matching strong clique ($\le 7$) |
| **Total** | **14,683** | **62** | **100% kernel-verified, zero `sorry`, standard axioms only** |

### 1.2 Static Soundness Scan

Scanning all Lean files under `ErdosProof/ErdosProof/` and `ErdosProof/ErdosProof.lean` for proof-bypass or unsafe constructs:

```sh
grep -rnE '\b(sorry|admit|axiom|unsafe|implemented_by|extern|native_decide|partial|opaque|postulate)\b' \
  ErdosProof/ErdosProof ErdosProof/ErdosProof.lean
```

returns **zero** occurrences in Lean code (only English prose occurrences of the verb "admit" inside comments/docstrings). `ErdosProof/lakefile.toml` sets `relaxedAutoImplicit = false`. The only `set_option` in the codebase is a local `set_option maxHeartbeats 800000 in` above `k24_reduction_20` in `K24K23.lean` (a pure elaborator budget setting, not a soundness option).

### 1.3 Complete 62-Theorem Axiom Audit

Reproducible command:

```sh
cd ErdosProof
lake build
lake env lean scripts/audit_axioms.lean
```

Every single one of the **62** top-level declarations audited by [`ErdosProof/scripts/audit_axioms.lean`](ErdosProof/scripts/audit_axioms.lean) prints strictly `[propext, Classical.choice, Quot.sound]`:

- **`FourCutGluing.lean` (10):** `hall_gluing_perm`, `hall_gluing_perm_sharp`, `sharpness_k18`, `LooplessMultigraph.contractCompl_maxDegreeLe`, `LooplessMultigraph.contractCompl_size_lt`, `gluing_strong_coloring_general`, `gluing_strong_coloring_Delta`, `gluing_strong_coloring_19`, `minimal_counterexample_no_nontrivial_cut`, `minimal_counterexample_no_nontrivial_4cut_19`.
- **`ImprovedGluing.lean` (9):** `hall_gluing_perm_or_extremal`, `gluing_strong_coloring_extremal`, `gluing_strong_coloring_non_matching`, `gluing_strong_coloring_non_induced_matching`, `gluing_strong_coloring_deg_drop`, `gluing_strong_coloring_bilateral_common_neighbor`, `gluing_strong_coloring_18_non_induced_matching`, `gluing_strong_coloring_cubic_10`, `methodological_sharpness`.
- **`StructuralReductions.lean` (15):** `parallel_edge_reduction_general`, `parallel_edge_reduction_18`, `minimal_counterexample_simple_18`, `deg_le_two_reduction`, `deg_three_extension_20`, `deg_three_adj_deg_le_three_20`, `deg_three_dist2_deg_le_three_20`, `deg_three_in_triangle_20`, `deg_three_in_four_cycle_20`, `exists_simple_noncolorable_subgraph_general`, `minimal_simple_counterexample_no_nontrivial_4cut_19`, `subgraph_density_of_cut_ge_five`, `minimal_counterexample_min_deg_three`, `minimal_counterexample_no_adj_deg_three_20`, `minimal_counterexample_no_dist2_deg_three_20`.
- **`DenseSubgraphs.lean` (3):** `diamond_reduction_19`, `k4_reduction_19`, `k33_reduction_20`.
- **`K24K23.lean` (8):** `k24_reduction_20`, `k23_case1_reduction_20`, `k23_case2_reduction_20`, `minimal_counterexample_no_diamond_19`, `minimal_counterexample_no_k4_19`, `minimal_counterexample_no_k33_20`, `minimal_counterexample_no_k24_20`, `minimal_counterexample_no_k23_20`.
- **`ShortCycleReductions.lean` (4):** `deg_three_nbr_in_triangle_20`, `minimal_counterexample_no_tri_at_deg3_neighbor_20`, `bowtie_reduction_20`, `minimal_counterexample_no_bowtie_20`.
- **`HouseDumbbellC3C4.lean` (6):** `house_reduction_20`, `minimal_counterexample_no_house_20`, `dumbbell_reduction_20`, `minimal_counterexample_no_dumbbell_20`, `c3_c4_vertex_reduction_20`, `minimal_counterexample_no_c3_c4_vertex_20`.
- **`StructuralBounds.lean` (7):** `closed_tri_edge_nbhd_edges_le_seven`, `closed_edge_nbhd_edges_le_ten`, `minimal_counterexample_closed_edge_nbhd_le_ten`, `minimal_counterexample_closed_tri_edge_nbhd_le_seven`, `triangle_edge_conflict_deg_le_twenty`, `minimal_counterexample_triangle_card_ge_15`, `strong_clique_matching_le_seven`.

---

## 2. Definition-by-Definition Mathematical Audit

### 2.1 Graph Representation (`LooplessMultigraph`)
- `structure LooplessMultigraph (V E : Type*)` stores `ends : E → V × V` and `loopless : ∀ e, (ends e).1 ≠ (ends e).2`.
- Every predicate (`Incident`, `Adj`, `Conflict`, `IsCutEdge`, `TouchesSet`, `IsParallel`, `IsSimple`) is explicitly symmetrized in `.1` and `.2`.
- Distinct parallel edges are distinct elements of `E` and contribute separately to vertex degrees.

### 2.2 Strong Edge-Coloring (`Conflict`, `IsStrongColoring`, `HasStrongColoring`)
- `Conflict e₁ e₂` holds iff `∃ u v, G.Incident u e₁ ∧ G.Incident v e₂ ∧ (u = v ∨ G.Adj u v)`.
- `IsStrongColoring φ` holds iff `∀ e₁ e₂, e₁ ≠ e₂ → G.Conflict e₁ e₂ → φ e₁ ≠ φ e₂`.
- Exact match to proper vertex coloring of $L(G)^2$ (equivalently, every color class is an induced matching).

### 2.3 Cut Contractions and Graph Operations
- `contractCompl G S` maps $S^c$ to `none`, preserves $S$ as `some ⟨v, hv⟩`, retains all edges touching $S$ (keeping parallel edges incident to `none`), and deletes edges wholly inside $S^c$ (preventing self-loops).
- `deleteEdge`, `deleteVertex`, `deleteVertices`, and `deleteVerticesAddEdge` (used in `k23_case2_reduction_20`) all preserve `loopless`, maintain exact degree invariants, and strictly decrease $|V| + |E|$ under the stated hypotheses.

### 2.4 Subtle Mathematical Edge Cases Caught During Formalization
1. **Necessity of simplicity in `gluing_strong_coloring_non_induced_matching`:** Lean's kernel rejected a naive multigraph claim that $a_i \sim a_j$ rules out $A_i = A_j$ at $k = \Delta t + \Delta - 2$: in a multigraph, $\Delta - 1$ parallel edges between $a_i$ and $a_j$ give $A_i = A_j$ of size $\Delta - 1$. The corrected theorem explicitly requires `G.IsSimple` and `3 ≤ Δ`, while the non-matching, degree-drop, and bilateral-common-neighbor corollaries hold for arbitrary loopless multigraphs.
2. **Outer-vertex overlap cases in $K_{2,4}$ (`k24_reduction_20`):** The informal sketch in earlier notes did not fully separate the case $d_U(w_0) \ge 2$ when $|I| = 5$ and $|J| = 1$ (where a single boundary edge $e_0$ conflicts with all $7$ other boundary edges). Formalization in `K24K23.lean` closed this case rigorously via the $I$-aware forbidden-color bound `k2m_forbidden_colors_le_of_I` and an explicit neighbor-degree analysis.
3. **Unconditional $K_{2,3}$ wrapper (`minimal_counterexample_no_k23_20`):** Properly dispatches all degenerate cases without extra assumptions: if either $a_r$ has no outer edge, $\deg(a_r) = 3$ in a 4-cycle contradicts `deg_three_in_four_cycle_20`; if $z_1 = z_2$, then $U \cup \{z_1\}$ yields either a diamond (contradicting `diamond_reduction_19`) or an induced $K_{2,4}$ (contradicting `k24_reduction_20`); otherwise $z_1 \neq z_2$ dispatches to `k23_case1_reduction_20` or `k23_case2_reduction_20`.

---

## 3. Three-Way Sharpness Distinction

1. **Combinatorial sharpness (`hall_gluing_perm_sharp`, `sharpness_k18` — Lean verified):** At $M = d(t+1) - 1$ ($d, t \ge 1$), pairwise disjoint $d$-sets $A_i$ and identical $d$-sets $B_i = B$ admit no avoiding permutation.
2. **Methodological sharpness (`methodological_sharpness` — Lean verified):** For every $\Delta \ge 2, t \ge 1$, the simple graph $G_{\Delta, t}$ (`starMatchGraph`, consisting of $2t$ disjoint stars $K_{1, \Delta-1}$ joined by an induced matching of size $t$) admits valid strong $(\Delta t + \Delta - 2)$-edge-colorings of both contractions $G_{\Delta,t}/S^c$ and $G_{\Delta,t}/S$ for which no cut-fixing permutation avoids all conflicts across the cut.
3. **Graph-theoretic sharpness (open):** Because $\chi'_s(G_{\Delta,t}) = 2\Delta - 1 \ll \Delta t + \Delta - 2$, allowing recoloring of the contractions can lower the threshold strictly below $\Delta t + \Delta - 1$ (e.g., at $(\Delta, t) = (3, 3)$, $k = 10$ suffices by Andersen 1992 / Horák–Qing–Trotter 1993 whereas $\Delta t + \Delta - 1 = 11$). Determining the exact recoloring threshold $k^*(\Delta, t)$ remains open.

---

## 4. Boundary Between Formally Verified and Computational Results

| Result | Formally Verified in Lean 4? | Verification Artifact |
| :--- | :---: | :--- |
| Avoiding permutation lemma & combinatorial sharpness | **Yes** | `FourCutGluing.lean` |
| Generalized gluing bound $k \ge \Delta t + \Delta - 1$ & essential 5-EC ($k \ge 19$) | **Yes** | `FourCutGluing.lean` |
| Extremal gluing dichotomy ($k \ge \Delta t + \Delta - 2$), cubic $k = 10$, $\Delta = 4$ $k = 18$, formalized methodological sharpness $G_{\Delta,t}$ | **Yes** | `ImprovedGluing.lean` |
| Parallel-edge reduction, pure simple-graph essential 5-EC ($k \ge 19$), subgraph density $\|E(G[S])\| \le 2\|S\| - 3$, $\delta \ge 3$, degree-3 spacing & $C_3/C_4$ | **Yes** | `StructuralReductions.lean` |
| Unconditional $K_4^-, K_4$ ($k \ge 19$) and induced $K_{3,3}, K_{2,4}, K_{2,3}$ ($k = 20$) | **Yes** | `DenseSubgraphs.lean`, `K24K23.lean` |
| Unconditional bowtie, house (chorded $C_5$), dumbbell, $C_3+C_4$ vertex-sharing, and deg-3-neighbor triangle reductions ($k = 20$) | **Yes** | `ShortCycleReductions.lean`, `HouseDumbbellC3C4.lean` |
| Closed edge-neighborhood sparsity ($\le 10$, $\le 7$ on triangles), triangle conflict degree ($\le 20$), unconditional triangle $|V(G)| \ge 15$, matching strong clique ($\le 7$) | **Yes** | `StructuralBounds.lean` |
| Independent `nauty` (`geng 2.9.3`) cross-check of all $8{,}943{,}749$ connected $4$-regular graphs ($n \le 16$) + $2{,}771{,}069$ graphs ($n=14, n_3=2$) | **No** (reproducible C++20 + `nauty`) | `counterexample-search/` |
| Exhaustive C1–C10 verification through $n \le 17$ ($4$-regular) and $n \le 18$ (deg-3), establishing $|V(G)| \ge 18$ | **No** (reproducible C++20) | `counterexample-search/` |
| Exhaustive check of connected $4$-regular simple graphs on $5 \le n \le 11$ ($1{,}040{,}468$ vertex-0-canonicalized graphs covering all $350$ isomorphism classes) | **No** (reproducible C++20) | `search/exhaustive_n11.cpp` |
| Heuristic search across $9{,}807{,}883$ graphs, exact SAT/DRAT certification & local freezing obstruction witnesses | **No** (reproducible C++20 / Python) | `counterexample-search/`, `search/`, `proof/` |

---

## 5. Independent Computational Audit Findings & Fixes (2026-11-28)

An independent audit of `counterexample-search/` against Brendan McKay's `nauty` (`geng` 2.9.3) uncovered and resolved four issues:
1. **Undirected max-flow residual-capacity bug fixed (`include/constraints.hpp`):** Both `small_edge_connectivity_capped` and `graph_edge_connectivity_capped` previously overwrote residual reverse capacity to `1` instead of tracking undirected capacity $\in \{0, 1, 2\}$ across double-cancellation paths. Fixed with exact 2-bit bitmask residual tracking (`c1`/`c2`) and `cap[ei]--; cap[rev[ei]]++;`, with regression Test 5 added to `src/test_suite.cpp`. Cross-checking all $8{,}943{,}749$ connected $4$-regular graphs ($n \le 16$) via `nauty` confirmed **0** false rejections had occurred in the earlier $n \le 16$ table.
2. **Shift UB fixed:** Guarded `~0u << (x + 1)` at `x = 31` (`constraints.hpp`) and `cadj[i] >> (i + 1)` at `i = 63` (`coloring.hpp`).
3. **Spanning-tree vs. induced-tree precision (`CONSTRAINTS.md`):** Clarified that for a degree-3 vertex $v_0$, `deg_three_extension_20` forces a $13$-vertex *spanning tree* in $B_2(v_0)$ (cross-branch edges inside $N_2(v_0)$ are permitted and occur in all $3$ eligible $n = 14, n_3 = 2$ graphs, confirmed independently via `geng -q -c -d3 -D4 14 27:27`).
4. **Corrected misreported DSATUR maxima & separated speedup factors (`RESULTS.md`):** Earlier `RESULTS.md` listed `max_dsat = 11, 12, 13` for $n = 9, 10, 11$ (impossible at $n = 10, 11$ where $\omega(L(G)^2) = 14$ is attained; true values are `9, 14, 14` under C1–C6, and all $n \le 11$ are eliminated under C1–C10). An ablation benchmark at $n = 11$ separated the previously conflated $18{,}310\times$ speedup into **$33.7\times$ implementation speedup** (twin-class symmetry breaking + canonical dedup) and **$423.5\times$ mathematical + root-fixing speedup** ($66.7\times$ pure pruning, $6.4\times$ 3-case root fixing).
