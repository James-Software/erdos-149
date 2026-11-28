# Mathematical Significance & Publication Assessment (`SIGNIFICANCE.md`)

---

## Executive Summary

| Dimension | Objective Verdict |
| :--- | :--- |
| **Mathematical Correctness** | **100% sound** for all 45 formalized theorems; the multigraph-vs.-simple-graph caveat is now resolved at $\Delta \le 4, k \ge 19$ (`minimal_simple_counterexample_no_nontrivial_4cut_19`) and explicitly documented as open for $\Delta \ge 5$. Combinatorial, methodological, and graph-theoretic sharpness are cleanly separated. |
| **Formal Verification** | **Complete, axiom-safe** Lean 4 + Mathlib formalization (**9,805 lines across 5 modules, 45 top-level theorems**, zero `sorry`, standard axioms only). |
| **Originality** | **Modest / localized:** the combinatorial matching core (`hall_gluing_perm` and `hall_gluing_perm_or_extremal`) follows directly from classical Frobenius–König / Hall matching; parallel-edge and low-degree reductions are already known. The candidate original contributions are the general cut-gluing bound $k \ge \Delta t + \Delta - 1$, its extremal structural refinement $k \ge \Delta t + \Delta - 2$ (hitting $k = 10$ for cubic non-induced-matching $3$-cuts and $k = 18$ for $\Delta = 4$ non-induced-matching $4$-cuts), pure simple-graph essential $5$-edge-connectivity + subgraph density at $k \ge 19$, and unconditional machine-checked dense-subgraph reductions at $k = 19, 20$. |
| **Progress on Erdős #149** | **Incremental structural preprocessing only.** Does **not** resolve Erdős Problem #149 and does not overcome the three fundamental barriers to $\chi'_s(G) \le 20$ at $\Delta = 4$ (degree-$3$ local freezing, short-cycle $C_3/C_4/C_5$ freezing, and the percolation threshold wall $5 > \Delta = 4$). |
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
3. **Unconditional Machine-Checked Dense-Subgraph Reductions (`DenseSubgraphs.lean`, `K24K23.lean`):**
   - Proves and formally verifies $K_4^-, K_4$-freeness for all $k \ge 19$ and induced $K_{3,3}, K_{2,4}, K_{2,3}$-freeness at $k = 20$ without assuming $4$-regularity or triangle-freeness, resolving subtle outer-vertex overlap cases in $K_{2,4}$.
4. **Reproducible Lean 4 Formalization (9,805 lines, 45 theorems):**
   - Provides a clean, axiom-safe, reusable formal library for strong edge-coloring of finite loopless multigraphs.

---

## 2. Why Erdős Problem #149 Remains Open

Erdős Problem #149 remains completely open at $\Delta = 4$ ($20 \le \max_{\Delta \le 4} \chi'_s(G) \le 21$) and for all $\Delta \ge 4$. As documented in [`note/strong_edge_coloring_gluing.pdf`](note/strong_edge_coloring_gluing.pdf) Section 7.1 and `proof/check_obstructions_and_k23.py`:

1. **Degree-$3$ local freezing:** Deleting a degree-$3$ vertex $v$ at $k = 20$ can leave all three incident edges with the same $2$-color list $\{1, 2\}$ while all $9$ edges incident to $N(v)$ in $G - v$ are simultaneously frozen.
2. **Short-cycle ($C_3, C_4, C_5$) freezing:** Deleting a triangle $K_3$ can collapse all $6$ boundary edges to the same $5$-color list while all $18$ adjacent edges are frozen; moreover $C_5 \boxtimes \overline{K_2}$ itself contains $C_4$ and $C_5$ and achieves $\chi'_s = 20$.
3. **Cut-size / percolation wall:** Triangles, $4$-cycles, and $5$-cycles in $4$-regular graphs have boundary cuts of sizes $6, 8, 10 > 5$, and HSY's percolation cascade requires threshold $5 > \Delta = 4$ at $k = 20$.

---

## 3. Applications & Dissemination Paths

- **Infinite non-planar $4$-regular families with $\chi'_s \le 20$:** Gluing $4$-regular building blocks (such as $K_5$, $C_5 \boxtimes \overline{K_2}$, or any of the $1{,}040{,}468$ computationally verified connected $4$-regular graphs on $n \le 11$) across $4$-edge-cuts yields infinite non-planar $4$-regular ($\text{mad} = 4$) families satisfying $\chi'_s \le 20$ in $O(1)$ time per gluing step.
- **Constructive $O(k^{2.5})$ gluing algorithm:** Hopcroft–Karp computes the avoiding permutation directly.
- **Realistic dissemination:** Best positioned as either (a) a concise **research note** (such as [`note/strong_edge_coloring_gluing.pdf`](note/strong_edge_coloring_gluing.pdf)) after expert human feedback on originality, (b) a reusable Section 2 lemma inside a larger paper attacking $\chi'_s \le 20$ or improved $\text{mad}$ bounds, or (c) an open-source Lean 4 formalization contribution.
