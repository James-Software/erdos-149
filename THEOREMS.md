# Verified Mathematical Statements and Status Classification (`THEOREMS.md`)

This document catalogs **all 62 formally verified top-level theorems** in the Lean 4 package `ErdosProof` (originally 45 theorems, expanded by 17 new theorems across `ShortCycleReductions.lean`, `HouseDumbbellC3C4.lean`, and `StructuralBounds.lean`), maps them to the self-contained proofs in [`note/strong_edge_coloring_gluing.tex`](note/strong_edge_coloring_gluing.tex) (companion PDF: [`note/strong_edge_coloring_gluing.pdf`](note/strong_edge_coloring_gluing.pdf)), and explicitly distinguishes:

1. **Established Mathematics** (classical or published results independently formalized here),
2. **Candidate Original Contributions** (results or sharpenings not located in the accessible strong edge-coloring literature, subject to expert review), and
3. **Unresolved Conjectures & Open Problems**.

---

## 0. Preliminaries and Notation

Let $G = (V, E, \mathrm{ends})$ be a finite loopless multigraph with maximum degree $\Delta(G) \le \Delta$. Two edges $e_1, e_2 \in E$ **conflict** if there exist endpoints $u$ of $e_1$ and $v$ of $e_2$ with $u = v$ or $u \sim_G v$. A **strong $k$-edge-coloring** $\phi : E \to \{0, \dots, k-1\}$ assigns distinct colors to distinct conflicting edges; $\chi'_s(G)$ is the minimum such $k$. For $S \subseteq V$, the **cut contraction** $G / S^c$ contracts $S^c$ to a single vertex $z^*$, deleting edges wholly inside $S^c$ and retaining parallel edges incident to $z^*$. A cut $E(S, S^c)$ is **nontrivial** if $|S| \ge 2$ and $|S^c| \ge 2$; $G$ is **essentially $m$-edge-connected** if every nontrivial edge-cut has size $\ge m$.

---

## 1. Combinatorial Core (`FourCutGluing.lean`, `ImprovedGluing.lean`)

*Classification:* **Established Mathematics** (elementary consequences of the classical Frobenius–König / Hall marriage theorem, formally verified in Lean 4).

- **Lemma 1.1 (`hall_gluing_perm`):** Let $d, t, M \in \mathbb{N}$ satisfy $M \ge d(t + 1)$, and let $A_1, \dots, A_t, B_1, \dots, B_t \subseteq [M]$ have $|A_i|, |B_i| \le d$. Then there exists $\pi \in \mathfrak{S}_M$ such that $\pi(B_i) \cap A_i = \emptyset$ for all $i$.
- **Theorem 1.2 (`hall_gluing_perm_sharp`, `sharpness_k18`):** Lemma 1.1 is combinatorially sharp at $M = d(t+1) - 1$ for every $d, t \ge 1$ (in particular $d = 3, t = 4, M = 14$, corresponding to $k = 18$).
- **Proposition 1.3 (`hall_gluing_perm_or_extremal`):** At $M = d(t+1) - 1$ ($d, t \ge 1$), either an avoiding permutation $\pi \in \mathfrak{S}_M$ exists, or $|A_i| = |B_i| = d$ for all $i$ and either $(A_1, \dots, A_t)$ are pairwise disjoint with $B_1 = \dots = B_t$ or $(B_1, \dots, B_t)$ are pairwise disjoint with $A_1 = \dots = A_t$.

---

## 2. Generalized & Extremal Edge-Cut Gluing (`FourCutGluing.lean`, `ImprovedGluing.lean`)

*Classification:* **Candidate Original Contribution** (application of classical Frobenius–König / Hall matching and its exact extremal characterization to strong edge-coloring cut-gluing; improves Huang–Santana–Yu 2018 Lemma 2.2 from $2t\Delta - t$ to $\Delta t + \Delta - 1$ and $\Delta t + \Delta - 2$).

- **Theorem 2.1 (`gluing_strong_coloring_general`, `gluing_strong_coloring_Delta`, `gluing_strong_coloring_19`):** For any finite loopless multigraph $G$ with $\Delta(G) \le \Delta$ ($\Delta \ge 1$) and edge-cut $F = E(S, S^c)$ of size $t$, if $k \ge \Delta t + \Delta - 1 = (\Delta - 1)(t + 1) + t$ and both $G/S^c$ and $G/S$ admit strong $k$-edge-colorings, then $G$ admits a strong $k$-edge-coloring. In particular, for $t \le \Delta$, $k \ge \Delta^2 + \Delta - 1$ suffices ($\Delta = 4$: $k \ge 19$).
- **Corollary 2.2 (`contractCompl_maxDegreeLe`, `contractCompl_size_lt`, `minimal_counterexample_no_nontrivial_cut`, `minimal_counterexample_no_nontrivial_4cut_19`):** For $\Delta \ge 1$ and $k \ge \Delta^2 + \Delta - 1$, every minimal loopless-multigraph counterexample to $\chi'_s(G) \le k$ is essentially $(\Delta + 1)$-edge-connected. At $\Delta = 4, k \ge 19$, every minimal counterexample is essentially $5$-edge-connected.
- **Theorem 2.3 (`gluing_strong_coloring_extremal`):** At $k \ge \Delta t + \Delta - 2$ ($\Delta \ge 2, t \ge 1$), if $G/S^c$ and $G/S$ admit strong $k$-edge-colorings, then either $G$ admits a strong $k$-edge-coloring, or simultaneously: (a) every cut endpoint has degree $\Delta$, (b) the cut is a matching, (c) if $G$ is simple and $\Delta \ge 3$, the cut is an induced matching, and (d) at least one side has no two distinct cut endpoints sharing an internal common neighbor.
- **Corollaries 2.4 (`gluing_strong_coloring_non_matching`, `gluing_strong_coloring_deg_drop`, `gluing_strong_coloring_bilateral_common_neighbor`, `gluing_strong_coloring_non_induced_matching`):** Each violation of conditions (a)–(d) forces strong $k$-edge-colorability already at $k \ge \Delta t + \Delta - 2$. (Simplicity and $\Delta \ge 3$ are genuinely required for the non-induced-matching corollary due to $(\Delta - 1)$-fold parallel edges.)
- **Corollaries 2.5 (`gluing_strong_coloring_cubic_10`, `gluing_strong_coloring_18_non_induced_matching`):**
  - For simple subcubic graphs ($\Delta \le 3$), non-induced-matching $3$-cuts glue at $k = 10$ (matching the exact Erdős–Nešetřil bound for cubic graphs).
  - For simple graphs with $\Delta \le 4$, non-induced-matching $4$-cuts glue at $k \ge 18$.
- **Theorem 2.6 (`methodological_sharpness`):** For every $\Delta \ge 2$ and $t \ge 1$, the simple graph $G_{\Delta, t}$ (`starMatchGraph`) admits valid strong $(\Delta t + \Delta - 2)$-edge-colorings of $G_{\Delta,t}/S^c$ and $G_{\Delta,t}/S$ for which no cut-fixing color permutation produces a valid coloring of $G_{\Delta,t}$.

---

## 3. Pure Simple-Graph Connectivity & Subgraph Density (`StructuralReductions.lean`)

*Classification:* Parallel-edge reduction is **Established Mathematics** (HSY 2018 Lemma 5.1 at $\Delta = 4$); the combined pure simple-graph essential $5$-edge-connectivity and subgraph-density corollaries at $k \ge 19$ are **Candidate Original Corollaries** of Theorem 2.1.

- **Lemma 3.1 (`parallel_edge_reduction_general`, `parallel_edge_reduction_18`, `minimal_counterexample_simple_18`, `exists_simple_noncolorable_subgraph_general`):** For $\Delta \ge 2$ and $k \ge 2\Delta^2 - 4\Delta + 2$ ($k \ge 18$ when $\Delta = 4$), deleting one of two parallel edges preserves non-$k$-colorability; hence every non-$k$-colorable loopless multigraph contains a non-$k$-colorable simple spanning subgraph.
- **Corollary 3.2 (`minimal_simple_counterexample_no_nontrivial_4cut_19`):** For $\Delta \le 4$ and $k \ge 19$, any minimal **simple-graph** counterexample to $\chi'_s(G) \le k$ is essentially $5$-edge-connected.
- **Corollary 3.3 (`subgraph_density_of_cut_ge_five`):** Every essentially $5$-edge-connected simple graph with $\Delta(G) \le 4$ satisfies $|E(G[S])| \le 2|S| - 3$ for every subset $S$ with $2 \le |S| \le |V(G)| - 2$.

---

## 4. Low-Degree & Unconditional Dense-Subgraph Reductions at $\Delta \le 4$ (`StructuralReductions.lean`, `DenseSubgraphs.lean`, `K24K23.lean`)

*Classification:* Low-degree reductions are **Established Mathematics** (Bensmail–Bonamy–Hocquard 2015; Lv–Li–Yu 2018). The unconditional $K_4^-/K_4$ ($k \ge 19$) and induced $K_{3,3}, K_{2,4}, K_{2,3}$ ($k = 20$) reductions strengthen HSY (2018) Lemmas 5.3–5.5 from $k = 21$ (with $4$-regularity and triangle-freeness) to $k = 19/20$ unconditionally and are **newly formally verified in Lean 4**.

- **Low-degree reductions (`deg_le_two_reduction`, `deg_three_extension_20`, `deg_three_adj_deg_le_three_20`, `deg_three_dist2_deg_le_three_20`, `deg_three_in_triangle_20`, `deg_three_in_four_cycle_20`, `minimal_counterexample_min_deg_three`, `minimal_counterexample_no_adj_deg_three_20`, `minimal_counterexample_no_dist2_deg_three_20`):** A minimal counterexample at $\Delta \le 4$ has $\delta(G) \ge 3$ ($k \ge 17$) and, at $k = 20$, no two degree-$3$ vertices at distance $\le 2$ and no degree-$3$ vertex on a $3$-cycle or $4$-cycle.
- **Dense-subgraph reductions (`diamond_reduction_19`, `k4_reduction_19`, `k33_reduction_20`, `k24_reduction_20`, `k23_case1_reduction_20`, `k23_case2_reduction_20`, and wrappers `minimal_counterexample_no_diamond_19`, `minimal_counterexample_no_k4_19`, `minimal_counterexample_no_k33_20`, `minimal_counterexample_no_k24_20`, `minimal_counterexample_no_k23_20`):** Without assuming $4$-regularity or triangle-freeness, a minimal counterexample at $\Delta \le 4$ contains no $K_4^-$ or $K_4$ (for all $k \ge 19$) and no induced $K_{3,3}$, $K_{2,4}$, or $K_{2,3}$ (at $k = 20$).

---

## 5. Unconditional Short-Cycle Interaction Reductions at $\Delta \le 4, k = 20$ (`ShortCycleReductions.lean`, `HouseDumbbellC3C4.lean`)

*Classification:* **Candidate Original Contributions** at $k = 20$ without $4$-regularity or triangle-freeness hypotheses (subject to expert literature review); `deg_three_nbr_in_triangle_20` is an explicit formalization of a direct consequence of `deg_three_extension_20`. Together, these four short-cycle reductions show that in any minimal counterexample to $\chi'_s(G) \le 20$ ($\Delta \le 4$), **every triangle is completely isolated from all other triangles (at distance $\ge 2$) and vertex-disjoint from all $4$-cycles**.

- **Degree-$3$ neighbor triangle exclusion (`deg_three_nbr_in_triangle_20`, `minimal_counterexample_no_tri_at_deg3_neighbor_20`):** No neighbor of a degree-$3$ vertex lies in a triangle at $k = 20$ (the opposite triangle edge is double-counted in $E_{\mathrm{dist2}}$, dropping the conflict count to $\le 17$).
- **Bowtie reduction (`bowtie_reduction_20`, `minimal_counterexample_no_bowtie_20`):** No two triangles share a vertex (all triangles are pairwise vertex-disjoint; pure 4-tier greedy extension on $G - U$).
- **House / chorded-$C_5$ reduction (`house_reduction_20`, `minimal_counterexample_no_house_20`):** No triangle shares an edge with a $4$-cycle (pure 6-tier greedy extension on $G - U$). Equivalently, the $6$ outer neighbors of every triangle form an independent set.
- **Dumbbell reduction (`dumbbell_reduction_20`, `minimal_counterexample_no_dumbbell_20`):** No two triangles are joined by an edge (all triangles lie at distance $\ge 2$; 4-tier greedy on outer edges and bridge plus an elementary 6-color list-selection lemma).
- **$C_3 + C_4$ vertex-sharing reduction (`c3_c4_vertex_reduction_20`, `minimal_counterexample_no_c3_c4_vertex_20`):** No triangle shares a vertex with a $4$-cycle (4-tier greedy on outer edges plus a 2-case explicit coloring exploiting the exact list inclusion $L(v u_1) \cap L(v u_2) \subseteq L(u_1 u_2)$).

---

## 6. Local Sparsity, Conflict-Degree, and Unconditional Order Bounds (`StructuralBounds.lean`)

*Classification:* **Candidate Original Structural Corollaries** (elementary consequences of Sections 4–5, formally verified in Lean 4).

- **Closed edge-neighborhood sparsity (`closed_edge_nbhd_edges_le_ten`, `minimal_counterexample_closed_edge_nbhd_le_ten`, `closed_tri_edge_nbhd_edges_le_seven`, `minimal_counterexample_closed_tri_edge_nbhd_le_seven`):** In any simple $\Delta \le 4$ graph that is diamond-free, $K_{2,3}$-free, bowtie-free, and house-free (hence in every minimal counterexample at $k = 20$), every edge $e_0 = (u, v)$ satisfies $|E(G[N_G[u] \cup N_G[v]])| \le 10$ (tight on $C_{12}(2,3)$ and eligible $n = 14..17$ graphs), and $|E(G[N_G[u] \cup N_G[v]])| \le 7$ if $e_0$ lies in a triangle (tight).
- **Triangle-edge conflict degree (`triangle_edge_conflict_deg_le_twenty`):** Every triangle edge in a $\Delta \le 4$ loopless multigraph conflicts with at most $20$ other edges (vs. $24$ for general edges — sharp to within $1$ of the $k = 20$ greedy threshold).
- **Unconditional triangle minimum-order bound (`minimal_counterexample_triangle_card_ge_15`):** Every minimal counterexample to $\chi'_s(G) \le 20$ ($\Delta \le 4$, **without** assuming $4$-regularity) that contains a triangle satisfies $|V(G)| \ge 15$ (chaining 7 verified reductions: $\delta \ge 3$, degree-3 not in/adjacent to $C_3$, diamond-free, bowtie-free, house-free, and $C_3+C_4$ vertex-disjointness).
- **Matching strong clique bound (`strong_clique_matching_le_seven`):** Every strong clique $K \subseteq E(G)$ forming a matching ($d_K(v) \le 1$) in a $\Delta \le 4$ graph satisfies $|K| \le 7$.

---

## 7. Unresolved Conjectures and Open Problems

1. **Erdős Problem #149 (Erdős–Nešetřil Conjecture, 1985):** Whether $\chi'_s(G) \le 20$ for all $\Delta(G) \le 4$ (and $\frac{5}{4}\Delta^2$ for even $\Delta \ge 4$) remains **open**.
2. **Graph-theoretic gluing sharpness $k^*(\Delta, t)$:** The least $k$ such that $\chi'_s(G/S^c) \le k$ and $\chi'_s(G/S) \le k$ imply $\chi'_s(G) \le k$ (allowing recoloring) remains **open** for $\Delta \ge 4, t \ge 2$ (in particular whether $k^*(4, 4) \le 18$).
3. **Pure simple-graph essential $(\Delta+1)$-edge-connectivity for $\Delta \ge 5$:** Eliminating parallel edges introduced by cut-contraction at the Erdős–Nešetřil threshold when $\Delta \ge 5$ remains **open** because greedy parallel-edge deletion requires $k \ge 2\Delta^2 - 4\Delta + 2 > \Delta^2 + \Delta - 1$.
4. **Isolated degree-$3$ vertices, isolated triangles, and $C_4/C_5$ freezing at $\Delta = 4, k = 20$:** Although triangles are now proved completely isolated from one another and vertex-disjoint from all $4$-cycles, eliminating isolated degree-$3$ vertices, isolated triangles, and general $4$-/$5$-cycles at $k = 20$ still encounters local freezing obstructions and requires non-local recoloring or new global methods beyond local SDR and cut-gluing.
5. **Universal strong clique bound $\omega(L(G)^2) \le 10$ on the constrained manifold:** Exhaustive verification across all $8{,}943{,}749$ connected $4$-regular graphs ($n \le 16$), all $17{,}341$ eligible $n = 17$ graphs, and non-regular hill-climbing supports $\omega(L(G)^2) \le 10$ for diamond/$K_{2,3}$/bowtie/house-free $\Delta \le 4$ graphs (which by the fractional Reed bound would yield $\chi'_{sf}(G) \le 17.5$); while $|E(G[N_G[u] \cup N_G[v]])| \le 10$ is formally proved, a complete universal proof for strong cliques with outer edges remains open.
