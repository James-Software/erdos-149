# Mathematical Significance & Publication Assessment (`SIGNIFICANCE.md`)

---

## Executive Summary

| Dimension | Objective Verdict |
| :--- | :--- |
| **Mathematical Correctness** | **100% sound** for all **62** formalized theorems; the multigraph-vs.-simple-graph caveat is resolved at $\Delta \le 4, k \ge 19$ (`minimal_simple_counterexample_no_nontrivial_4cut_19`) and explicitly documented as open for $\Delta \ge 5$. Combinatorial, methodological, and graph-theoretic sharpness are cleanly separated, and Lean-verified bounds are strictly separated from empirical observations (e.g., $\omega(L(G)^2) \le 10$ is stated as a conjecture, not a theorem). |
| **Formal Verification** | **Complete, axiom-safe** Lean 4 + Mathlib formalization (**14,683 lines across 8 modules, 62 top-level theorems**, zero `sorry`, standard axioms only). |
| **Originality** | **Modest / localized:** the combinatorial matching core (`hall_gluing_perm` and `hall_gluing_perm_or_extremal`) follows directly from classical Frobenius–König / Hall matching; parallel-edge and low-degree reductions are already known. The candidate original contributions are the general cut-gluing bound $k \ge \Delta t + \Delta - 1$, its extremal structural refinement $k \ge \Delta t + \Delta - 2$ (hitting $k = 10$ for cubic non-induced-matching $3$-cuts and $k = 18$ for $\Delta = 4$ non-induced-matching $4$-cuts), pure simple-graph essential $5$-edge-connectivity + subgraph density at $k \ge 19$, the unconditional dense-subgraph ($K_4^-, K_4, K_{3,3}, K_{2,4}, K_{2,3}$) and short-cycle (bowtie, house, dumbbell, $C_3$–$C_4$ vertex) reductions at $k = 20$, and the resulting local $L(G)^2$ structural bounds (including $|V(G)| \ge 15$ for any triangle-containing minimal counterexample and $\deg_{L(G)^2}(e) \le 20$ on triangle edges). |
| **Progress on Erdős #149** | **Substantive structural & computational preprocessing, but problem remains OPEN.** Eliminates entire dense short-cycle classes around triangles at $k = 20$ (cutting the $n = 16$ eligible $4$-regular search space by **$349.5\times$** and advancing the independently audited exhaustive lower bound to **$|V(G)| \ge 18$**, with degree-$3$ minimal counterexamples ruled out for $|V(G)| \le 18$), and explains the structural gap via exact local sparsity bounds on $L(G)^2$. Does **not** resolve Erdős Problem #149 and does not overcome the three fundamental barriers to $\chi'_s(G) \le 20$ at $\Delta = 4$ (isolated degree-$3$ local freezing, isolated triangle/$C_4$/$C_5$ freezing, and the percolation threshold wall $5 > \Delta = 4$). |
| **Publication Suitability** | **Suitable as a concise mathematical note or formal-verification artifact**, after expert human feedback on originality; **not** a major journal breakthrough paper on Erdős Problem #149. |

---

## 1. Taxonomy of Contributions

### 1.1 Already Known in the Literature
- **Parallel-edge reduction (`parallel_edge_reduction_18`, `parallel_edge_reduction_general`):** Identical to Huang, Santana, and Yu (2018) Lemma 5.1 at $\Delta = 4$, generalized by greedy counting to $2\Delta^2 - 4\Delta + 2$.
- **Minimum degree $\ge 3$ and degree-$3$ spacing at $k = 20$ (`deg_le_two_reduction`, `deg_three_*_20`):** Standard in the maximum-average-degree strong edge-coloring literature for $\Delta = 4$ (Bensmail, Bonamy, & Hocquard 2015; Lv, Li, & Yu 2018).

### 1.2 Direct Consequences of Classical Mathematics
- **Avoiding permutation lemma (`hall_gluing_perm`), sharpness (`hall_gluing_perm_sharp`), and extremal dichotomy (`hall_gluing_perm_or_extremal`):** Direct elementary consequences of the classical Frobenius–König / Hall bipartite matching theorem.

### 1.3 Candidate Original Contributions
1. **Generalized Strong Edge-Coloring Cut-Gluing Bound ($k \ge \Delta t + \Delta - 1$) & Pure Simple-Graph Essential $5$-Edge-Connectivity:**
   - Improves Huang, Santana, and Yu (2018) Lemma 2.2 ($2t\Delta - t$) to $\Delta t + \Delta - 1$.
   - For $t \le \Delta$, gives $k \ge \Delta^2 + \Delta - 1$, which lies at or below the Erdős–Nešetřil threshold for every $\Delta \ge 4$.
   - At $\Delta = 4, k \ge 19$, combines with parallel-edge reduction ($k \ge 18$) to yield **pure simple-graph essential $5$-edge-connectivity** and the **subgraph density bound** $|E(G[S])| \le 2|S| - 3$ (`subgraph_density_of_cut_ge_five`).
2. **Extremal Structural Refinement at $k \ge \Delta t + \Delta - 2$ (`ImprovedGluing.lean`):**
   - Characterizes the exact obstruction to permutation gluing one color below $\Delta t + \Delta - 1$: full-degree matching cut, no bilateral common neighbors, and (for simple graphs with $\Delta \ge 3$) induced matching — with simplicity formally shown to be necessary.
   - Reaches **$k = 10$** for simple subcubic non-induced-matching $3$-cuts (exact Erdős–Nešetřil threshold for $\Delta = 3$) and **$k = 18$** for $\Delta = 4$ non-induced-matching $4$-cuts.
   - Formalizes the explicit simple-graph family $G_{\Delta, t}$ (`methodological_sharpness`), rigorously separating combinatorial, methodological, and graph-theoretic sharpness.
3. **Unconditional Machine-Checked Dense-Subgraph & Short-Cycle Reductions (`DenseSubgraphs.lean`, `K24K23.lean`, `ShortCycleReductions.lean`, `HouseDumbbellC3C4.lean`):**
   - Proves and formally verifies $K_4^-, K_4$-freeness for all $k \ge 19$, induced $K_{3,3}, K_{2,4}, K_{2,3}$-freeness at $k = 20$, and **bowtie-, house-, dumbbell-, and $C_3$–$C_4$-vertex-freeness** (plus no triangle at a neighbor of a degree-$3$ vertex) at $k = 20$ without assuming $4$-regularity or triangle-freeness.
   - Forces every triangle in a minimal counterexample to be strictly isolated (disjoint $1$-neighborhoods, no chords, no adjacent $C_4$s, no adjacent triangles), yielding an unconditional Lean-verified lower bound **$|V(G)| \ge 15$** whenever $G$ contains a triangle (`minimal_counterexample_triangle_card_ge_15`).
4. **Exact Local $L(G)^2$ Structural Bounds (`StructuralBounds.lean`):**
   - Formally proves that every triangle edge satisfies $|E(G[N_G[u]\cup N_G[v]])| \le 7$ (tight) and $\deg_{L(G)^2}(e) \le 20$ (showing that a triangle edge can be blocked only when all $20$ of its $L(G)^2$-neighbors use $20$ distinct colors!), every edge satisfies $|E(G[N_G[u]\cup N_G[v]])| \le 10$ (tight), and every matching strong clique has size $\le 7$.
   - Explains quantitatively why the strong clique number collapses (empirically $\omega(L(G)^2) \le 10$ across all eligible graphs tested, vs. $20$ in $C_5 \boxtimes \overline{K_2}$), while keeping the full $\omega(L(G)^2) \le 10$ bound honestly marked as an open conjecture.
5. **Independently Audited Computational Frontier & Reproducible Lean 4 Formalization (14,683 lines, 62 theorems):**
   - Provides a clean, axiom-safe, reusable formal library for strong edge-coloring of finite loopless multigraphs.
   - Cross-checked 100% of connected $4$-regular graphs on $n \le 16$ ($8{,}943{,}749$ graphs) against Brendan McKay's `nauty` (`geng`), audited and fixed an undirected max-flow residual-capacity bug in `counterexample-search/`, and extended the certified minimal-counterexample lower bound from $|V(G)| \ge 17$ to **$|V(G)| \ge 18$** (with degree-$3$ minimal counterexamples ruled out for $|V(G)| \le 18$).

---

## 2. Ranked Evaluation of New Research Findings (Phase 6)

| Rank | Finding | Correctness | Originality | Significance | Contribution to Erdős #149 |
| :---: | :--- | :--- | :--- | :--- | :--- |
| **1** | **Unconditional $k = 20$ short-cycle suite (bowtie, house, dumbbell, $C_3$–$C_4$ vertex) + triangle isolation** (`ShortCycleReductions.lean`, `HouseDumbbellC3C4.lean`) | Lean 4 kernel-verified (standard axioms only) | Medium (unconditional at $k = 20$ without $4$-regularity) | High structural pruning ($349.5\times$ reduction at $n=16$; collapses $n=16$ triangle-containing eligible graphs to $4$) | Eliminates all non-isolated triangle configurations at $k = 20$; isolates the exact residual triangle barrier (strictly isolated triangles with $\deg_{L^2}(e) \le 20$). |
| **2** | **Exact local $L(G)^2$ sparsity & triangle-order bounds** (`StructuralBounds.lean`: $|V(G)| \ge 15$ with triangle, $|E(N[u]\cup N[v])| \le 7/10$, $\deg_{L^2}(e) \le 20$ on triangle edges, matching strong clique $\le 7$) | Lean 4 kernel-verified (standard axioms only) | Medium (explicitly derived from the $k=20$ forbidden family) | High diagnostic value (explains the $\omega(L^2)$ collapse and why greedy/DSATUR stays far below $20$) | Clarifies the structural gap: every triangle edge in a minimal counterexample has at most $20$ $L(G)^2$-neighbors, making triangle edges almost-Brooks-reducible if $L(G)^2$ color-reuse can be forced. |
| **3** | **Independent `nauty` audit, max-flow bug fix, speedup ablation, and certified $|V(G)| \ge 18$ frontier** (`counterexample-search/`) | 100% `nauty`-verified ($n \le 16$ 4-reg + $n=14$ deg-3) + exact SAT/DRAT checked | Low–Medium (engineering & verification rigor) | High reliability (fixed real max-flow bug + $n=9..11$ DSATUR reporting errors + spanning-vs-induced tree phrasing) | Raises certified minimum counterexample order to $|V(G)| \ge 18$ (unconditionally) and $|V(G)| \ge 19$ (with any degree-$3$ vertex), and isolates the hardest $n=17$ structures. |
| **4** | **Conjectured $\omega(L(G)^2) \le 10$ bound for the C1–C10 family** (empirical across $n \le 16$ + directed search; NOT Lean-proved) | Empirically verified on all $n \le 16$ eligible graphs; **open in general** | Low–Medium (natural extremal question) | Medium (if proved, gives $\omega \le \frac{1}{2}k$, a prerequisite for fractional/local-sparsity attacks) | Points to a concrete, falsifiable intermediate conjecture ($\omega(L(G)^2) \le 10$ vs. $10$ achieved on $C_{12}(2,3)$ and $n=14..17$ eligible graphs). |

---

## 3. Why Erdős Problem #149 Remains Open

Erdős Problem #149 remains completely open at $\Delta = 4$ ($20 \le \max_{\Delta \le 4} \chi'_s(G) \le 21$) and for all $\Delta \ge 4$. As documented in [`note/strong_edge_coloring_gluing.tex`](note/strong_edge_coloring_gluing.tex) Section 6.1 and `proof/check_obstructions_and_k23.py`:

1. **Isolated degree-$3$ local freezing:** Deleting a degree-$3$ vertex $v$ at $k = 20$ can leave all three incident edges with the same $2$-color list $\{1, 2\}$ while all $9$ edges incident to $N(v)$ in $G - v$ are simultaneously frozen.
2. **Isolated short-cycle ($C_3, C_4, C_5$) freezing:** Although our new `ShortCycleReductions.lean` and `HouseDumbbellC3C4.lean` theorems eliminate every non-isolated triangle configuration (bowties, houses, dumbbells, $C_3$–$C_4$ vertices) and prove $\deg_{L(G)^2}(e) \le 20$ on every triangle edge, deleting a **strictly isolated** triangle $K_3$ still leaves $6$ boundary edges whose lists can collapse to the same $5$-color set while all $18$ adjacent edges are frozen; moreover $C_5 \boxtimes \overline{K_2}$ itself contains $C_4$ and $C_5$ and achieves $\chi'_s = 20$.
3. **Cut-size / percolation wall:** Isolated triangles, $4$-cycles, and $5$-cycles in $4$-regular graphs have boundary cuts of sizes $6, 8, 10 > 5$, and HSY's percolation cascade requires threshold $5 > \Delta = 4$ at $k = 20$.

---

## 4. Applications & Dissemination Paths

- **Infinite non-planar $4$-regular families with $\chi'_s \le 20$:** Gluing $4$-regular building blocks (such as $K_5$, $C_5 \boxtimes \overline{K_2}$, or any of the $1{,}040{,}468$ computationally verified connected $4$-regular graphs on $n \le 11$) across $4$-edge-cuts yields infinite non-planar $4$-regular ($\text{mad} = 4$) families satisfying $\chi'_s \le 20$ in $O(1)$ time per gluing step.
- **Constructive $O(k^{2.5})$ gluing algorithm:** Hopcroft–Karp computes the avoiding permutation directly.
- **Realistic dissemination:** Best positioned as either (a) a concise **research note** (such as [`note/strong_edge_coloring_gluing.pdf`](note/strong_edge_coloring_gluing.pdf)) after expert human feedback on originality, (b) a reusable Section 2 lemma inside a larger paper attacking $\chi'_s \le 20$ or improved $\text{mad}$ bounds, or (c) an open-source Lean 4 formalization contribution.
