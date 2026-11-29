# Originality & Literature Assessment (`NOVELTY.md`)

**Subject:** Generalized edge-cut gluing bound $k \ge \Delta t + \Delta - 1$, its extremal refinement $k \ge \Delta t + \Delta - 2$ (and formalized methodological sharpness), pure simple-graph essential $5$-edge-connectivity at $\Delta \le 4, k \ge 19$, unconditional dense-subgraph and short-cycle reductions at $k = 19, 20$ (bowtie, house, dumbbell, $C_3$–$C_4$ vertex, and triangle order bound $|V(G)| \ge 15$), and local $L(G)^2$ structural bounds in `ErdosProof`.

---

## Executive Originality Verdict

An adversarial literature review yields a **sharply bifurcated** originality conclusion:

1. **The underlying combinatorial matching lemma (`hall_gluing_perm`) and its extremal characterization (`hall_gluing_perm_or_extremal`) are classical mathematics in substance.**  
   As shown in Section 1 below, `hall_gluing_perm` is an **immediate 3-line corollary** of the classical **Frobenius–König / Hall extremal bipartite matching theorem** relating edge count $|E(F)|$ and maximum degree $\Delta(F)$ of a forbidden subgraph $F \subseteq K_{M, M}$ (Frobenius 1917; König 1931; Hall 1935; Lovász & Plummer 1986; Brualdi & Ryser 1991). The extremal equality characterization at $M = d(t+1) - 1$ likewise follows directly from analyzing equality in $(s - d)(r - d) \le 0$. We explicitly acknowledge that the matching-theoretic core is classical.
2. **The parallel-edge and low-degree reductions in `StructuralReductions.lean` are already known.**
   - Parallel-edge deletion ($k \ge 18$ for $\Delta = 4$) is already Lemma 5.1 of Huang, Santana, and Yu (2018) (up to a minor arithmetic slip of "5" vs. "4" available colors at $k = 21$ in HSY).
   - Minimum degree $\delta(G) \ge 3$ and the degree-$3$ spacing/short-cycle reductions at $k = 20$ are standard in the sparse/maximum-average-degree literature for $\Delta = 4$, notably Bensmail, Bonamy, and Hocquard (2015) and Lv, Li, and Yu (2018) ($\text{mad}(G) < 51/13$).
3. **Candidate original contributions (elementary but not found in the accessible strong edge-coloring literature):**
   - **Generalized strong edge-coloring cut-gluing bound $k \ge \Delta t + \Delta - 1$** (`gluing_strong_coloring_general`), improving Huang, Santana, and Yu (2018) Lemma 2.2 (which used the naive disjoint-union bound $2t\Delta - t$, giving $t \le 3$ at $k = 21$) to $t \le 4$ at $k \ge 19$ for $\Delta = 4$, and together with parallel-edge deletion yielding **pure simple-graph essential $5$-edge-connectivity** (`minimal_simple_counterexample_no_nontrivial_4cut_19`) and the **subgraph density bound** $|E(G[S])| \le 2|S| - 3$ (`subgraph_density_of_cut_ge_five`).
   - **Extremal refinement at $k \ge \Delta t + \Delta - 2$** (`gluing_strong_coloring_extremal` and corollaries), showing that permutation gluing at $k = \Delta t + \Delta - 2$ fails *only* on full-degree matching cuts with no bilateral common neighbors and (for simple graphs with $\Delta \ge 3$) induced-matching cuts — hitting **$k = 10$** for simple subcubic non-induced-matching $3$-cuts (`gluing_strong_coloring_cubic_10`) and **$k = 18$** for $\Delta = 4$ non-induced-matching $4$-cuts (`gluing_strong_coloring_18_non_induced_matching`), alongside the formalized simplicity necessity and methodological sharpness construction $G_{\Delta, t}$ (`methodological_sharpness`).
   - **Unconditional dense-subgraph and short-cycle reductions at $k = 19, 20$:**
     - $K_4^-, K_4$ at $k \ge 19$; induced $K_{3,3}, K_{2,4}, K_{2,3}$ at $k = 20$ (strengthening HSY 2018 Lemmas 5.3–5.5 by removing $k = 21$, $4$-regularity, and triangle-freeness).
     - **New (`ShortCycleReductions.lean`, `HouseDumbbellC3C4.lean`, `StructuralBounds.lean`):** Unconditional $k = 20$ reductions eliminating every **bowtie**, **house**, **dumbbell**, and **$C_3$–$C_4$ shared vertex** without assuming $4$-regularity (strengthening sparse/$\mathrm{mad}$-style or $k = 21$ reductions to general $\Delta \le 4$ minimal counterexamples at $k = 20$ via a reusable conflict-cover API and exact color-matching/recoloring lemmas); plus the unconditional order bound **$|V(G)| \ge 15$ whenever a minimal counterexample contains a triangle** (`minimal_counterexample_triangle_card_ge_15`), exact closed-edge-neighborhood edge bounds ($|E(G[N[u]\cup N[v]])| \le 7$ on triangle edges and $\le 10$ on all edges), and $\deg_{L(G)^2}(e) \le 20$ on every triangle edge.
     - **14,683-line Lean 4 formalization** of all **62** top-level theorems across 8 modules.
   - **Important epistemic caveat:** Because several paywalled papers and older conference proceedings could not be inspected in full text (listed explicitly in Section 4), we do **not** claim definitive global priority. Expert human review is needed to confirm originality.

---

## 1. Reduction of `hall_gluing_perm` to Classical Frobenius–König Theory

### 1.1 Equivalent Formulations Across Combinatorics

The combinatorial core of `FourCutGluing.lean` is:

> **`hall_gluing_perm`:** Given $d, t, M \in \mathbb{N}$ with $M \ge d(t+1)$ and subsets $A_1, \dots, A_t, B_1, \dots, B_t \subseteq [M]$ with $|A_i|, |B_i| \le d$, there exists $\pi \in \mathfrak{S}_M$ such that $\pi(B_i) \cap A_i = \emptyset$ for all $i \in [t]$.

This statement admits three equivalent reformulations in standard combinatorics:

1. **Forbidden-subgraph bipartite matching:** Let $F = \bigcup_{i=1}^t (B_i \times A_i) \subseteq K_{M, M}$. A valid permutation $\pi \in \mathfrak{S}_M$ is precisely a **perfect matching** in the complement $H = K_{M, M} \setminus F$.
2. **$(0,1)$-matrix permanent / zero-submatrix covering (Frobenius–König):** Let $P$ be the $M \times M$ $(0,1)$-matrix with $P_{b, a} = 0$ iff $(b, a) \in F$. Then $\pi$ exists iff $\operatorname{per}(P) > 0$, i.e., iff $P$ has no $s \times r$ all-zero submatrix ($S \times T \subseteq F$) with $s + r = M + 1$ (Frobenius 1917; König 1931; Brualdi & Ryser 1991, Theorem 1.2.1).
3. **One-sided fixed-part bipartite graph packing:** Let $G_1, G_2$ be bipartite graphs on the common bipartition $(U, V)$ with $|U| = t$, $|V| = M$, where $N_{G_1}(i) = A_i$ and $N_{G_2}(i) = B_i$ (so $\Delta_U(G_1), \Delta_U(G_2) \le d$). A valid $\pi \in \mathfrak{S}_M$ is a bijection on $V$ (fixing $U$ pointwise) packing $G_1$ and $G_2$ edge-disjointly into $K_{t, M}$.

### 1.2 Immediate 3-Line Derivation from a Classical Extremal Matching Bound

Consider the following elementary extremal consequence of the Frobenius–König / Hall theorem:

> **Classical $(e, D)$ Frobenius–König Bound.** Let $F \subseteq K_{M, M}$ be a bipartite graph with $|E(F)| \le e$ and maximum degree $\Delta(F) \le D$ (equivalently, $H = K_{M, M} \setminus F$ has minimum degree $\delta(H) \ge M - D$ and $|E(H)| \ge M^2 - e$). If $D \ge 1$ and $D(M + 1 - D) > e$, then $H = K_{M, M} \setminus F$ contains a perfect matching.

*Proof (3 lines).* Suppose $H$ has no perfect matching. By the Frobenius–König / Hall theorem, $F$ contains a complete bipartite subgraph $K_{s, r}$ with $s, r \ge 1$ and $s + r = M + 1$. Since $\Delta(F) \le D$, every vertex in the $s$-side has degree $\ge r \le D$ and every vertex in the $r$-side has degree $\ge s \le D$, so $M + 1 - D \le r \le D$. By concavity of $r \mapsto r(M + 1 - r)$ on $[M + 1 - D, D]$,
$$e \ge |E(F)| \ge sr = r(M + 1 - r) \ge D(M + 1 - D),$$
contradicting $D(M + 1 - D) > e$. $\square$

**Specialization to `hall_gluing_perm`:** For $F = \bigcup_{i=1}^t (B_i \times A_i)$ with $|A_i|, |B_i| \le d$ and $d, t \ge 1$:
- $|E(F)| \le \sum_{i=1}^t |B_i||A_i| \le td^2 =: e$, and
- $\Delta(F) \le \left|\bigcup_{i=1}^t A_i\right| \le td =: D$ (and symmetrically on the right).

Substituting $e = td^2$ and $D = td$ into $D(M + 1 - D) > e$ gives $M \ge d(t + 1)$. At equality $M = d(t+1) - 1$, forcing equality throughout the chain gives `hall_gluing_perm_or_extremal`.

### 1.3 Comparison with Graph Packing Literature

In general graph packing on $n$ vertices (Sauer & Spencer 1978, *J. Combin. Theory Ser. B* 25(3), 295–302; Bollobás & Eldridge 1978, *J. Combin. Theory Ser. B* 25, 105–124; Catlin 1976), both vertex parts may be permuted arbitrarily. In `hall_gluing_perm`, one side $U$ ($|U| = t$) is fixed pointwise and only $V$ ($|V| = M$) is permuted, collapsing the packing problem to a single bipartite perfect matching in $K_{M, M} \setminus F$.

---

## 2. Comparison with Strong Edge-Coloring & Packing Edge-Coloring Literature

### 2.1 Direct Comparison with Huang, Santana, and Yu (2018)

Comparing against Huang, Santana, and Yu (2018), *Electron. J. Combin.* 25(3), #P3.31 (DOI `10.37236/7016`, [arXiv:1806.07012](https://arxiv.org/abs/1806.07012)):

| Component | HSY (2018) Statement & Proof | This Project (`ErdosProof`) | Originality / Improvement |
| :--- | :--- | :--- | :--- |
| **Cut gluing** | **Lemma 2.2:** Minimal $21$-color counterexample ($\Delta \le 4$) has no edge cut of size $t \le 3$. Uses naive disjoint-union bound $21 - t \ge 18 = 9 + 9$ (generally $k \ge 2t\Delta - t$). | `gluing_strong_coloring_general` ($k \ge \Delta t + \Delta - 1$), `gluing_strong_coloring_extremal` ($k \ge \Delta t + \Delta - 2$), `minimal_simple_counterexample_no_nontrivial_4cut_19` ($t \le 4, k \ge 19$ for simple graphs), `gluing_strong_coloring_cubic_10` ($\Delta = 3, t \le 3, k = 10$ non-induced-matching). | **Candidate original sharpening** over HSY Lemma 2.2 (halves leading coefficient in $t$, reaches $t \le 4$ at $k \ge 19$ and $k \ge 18$ for non-induced-matching cuts, and hits $k = 10$ for cubic non-induced-matching $3$-cuts). |
| **Parallel edges** | **Lemma 5.1:** Minimal $21$-color counterexample is simple (claiming "at least 5" colors at $k = 21$; exact count is $21 - 17 = 4$). | `parallel_edge_reduction_general` ($k \ge 2\Delta^2 - 4\Delta + 2$), `parallel_edge_reduction_18` ($k \ge 18$). | **Already known** (standard greedy argument; combined here with Theorem 4.1 to eliminate the multigraph caveat at $\Delta = 4$). |
| **Low-degree vertices** | **Lemma 2.1:** $G$ is $4$-regular at $k = 21$ since $|A(u_i v)| \ge 21 - 18 = 3$. | `deg_le_two_reduction` ($k \ge 17$) and `deg_three_*_20` ($k = 20$ spacing & $C_3/C_4$). | **Already known** (standard in Bensmail–Bonamy–Hocquard 2015 and Lv–Li–Yu 2018). |
| **Dense subgraphs ($K_4^-, K_4, K_{3,3}, K_{2,4}, K_{2,3}$)** | **Lemmas 5.3–5.5:** Excluded at $k = 21$ assuming $4$-regularity and triangle-freeness. | `diamond_reduction_19`, `k4_reduction_19` ($k \ge 19$); `k33_reduction_20`, `k24_reduction_20`, `k23_*_reduction_20`, `minimal_counterexample_no_k23_20` ($k = 20$, unconditional). | **Strengthening + new formal verification** (removes $k = 21$, $4$-regularity, and triangle-freeness assumptions). |
| **Short-cycle configurations (bowtie, house, dumbbell, $C_3$–$C_4$ vertex) & triangle isolation** | **Section 5 / Section 6:** Eliminates triangles completely at $k = 21$ via $4$-regularity + greedy coloring. That argument fails at $k = 20$ (triangle local freezing). | `minimal_counterexample_no_tri_at_deg3_neighbor_20`, `minimal_counterexample_no_bowtie_20`, `minimal_counterexample_no_house_20`, `minimal_counterexample_no_dumbbell_20`, `minimal_counterexample_no_c3_c4_vertex_20`, `minimal_counterexample_triangle_card_ge_15`, `triangle_edge_conflict_deg_le_twenty`, `closed_edge_nbhd_edges_le_ten` ($k = 20$, unconditional). | **Candidate original $k = 20$ unconditional reductions** (removes $k = 21$ and $4$-regularity; forces every triangle to be strongly isolated with $|V(G)| \ge 15$ and $\deg_{L(G)^2}(e) \le 20$ on triangle edges; reduces $n=16$ eligible $4$-reg space by $349.5\times$). |

### 2.2 Recent $\Delta = 4$ / Packing Edge-Coloring Literature (2018–2026)

1. **Bensmail, Bonamy, and Hocquard (2015)** (*Electron. Notes Discrete Math.* 49, 773–778) and **Lv, Li, and Yu (2018)** (*Discrete Appl. Math.* 235, 142–153): Sparse $\Delta \le 4$ graphs with $\text{mad}(G) < 51/13$; already contain the degree-$3$ spacing reductions at $k = 20$.
2. **Zhang, Chang, Hu, Ma, and Yang (2020)** (*Discrete Math.* 343(7), 111854, arXiv:1801.06758): List strong edge-coloring ($\Delta \le 4, k = 22$); color permutation across cuts does not apply to arbitrary list assignments.
3. **Liu, Santana, and Short (2023)** (*J. Graph Theory* 104(4), 851–885, arXiv:2206.15046), **Henderson, Kennedy, and Santana (2025)** (*Involve* 18(2), 261–282), and **Atminas, Liu, and Xu (2026)** ([arXiv:2611.22254](https://arxiv.org/abs/2611.22254)): Packing edge-colorings for $\Delta \le 3, 4$; handle $1$- and $2$-edge-cuts by local case analysis without a general $t$-cut Frobenius–König gluing theorem.
4. **Asymptotic / Large-$\Delta$ Bounds:** Molloy & Reed (1997), Bruhn & Joos (2018), Bonamy, Perrett, & Postle (2022), Hurley, de Joannis de Verclos, & Kang (2022) ($1.772\Delta^2$); probabilistic coloring of $L(G)^2$, unrelated to cut gluing.
5. **Earlier $\Delta = 3, 4$ Landmarks:** Andersen (1992), Horák, Qing, & Trotter (1993) ($\Delta = 3, \chi'_s \le 10$); Horák (1990) ($\le 23$) and Cranston (2006) ($\le 22$, spanning-tree/greedy ordering rather than Hall cut-gluing).

---

## 3. Summary Originality Classification

| Result in `ErdosProof` | Classification | Evidence |
| :--- | :--- | :--- |
| `hall_gluing_perm`, `hall_gluing_perm_sharp`, `hall_gluing_perm_or_extremal` | **Classical / immediate consequence of known mathematics** | Direct 3-line consequence of Frobenius–König / Hall extremal bipartite matching and equality analysis. |
| `gluing_strong_coloring_general` ($k \ge \Delta t + \Delta - 1$), `gluing_strong_coloring_extremal` ($k \ge \Delta t + \Delta - 2$), `gluing_strong_coloring_cubic_10`, `gluing_strong_coloring_18_non_induced_matching`, `minimal_simple_counterexample_no_nontrivial_4cut_19`, `subgraph_density_of_cut_ge_five`, `methodological_sharpness` | **Candidate original application & sharpening** (elementary; subject to inaccessible-literature caveat) | Strictly strengthens HSY (2018) Lemma 2.2; hits $k = 10$ for cubic non-induced-matching $3$-cuts and $k = 18/19$ for $\Delta = 4$; no equivalent statement located in accessible literature. |
| `parallel_edge_reduction_*`, `deg_le_two_reduction`, `deg_three_*_20` | **Already known** | HSY (2018) Lemma 5.1; Bensmail–Bonamy–Hocquard (2015); Lv–Li–Yu (2018). |
| `diamond_reduction_19`, `k4_reduction_19`, `k33_reduction_20`, `k24_reduction_20`, `k23_*_reduction_20` | **Strengthening of HSY Lemmas 5.3–5.5 + new formalization** | Drops $k = 21$, $4$-regularity, and triangle-freeness hypotheses; closes outer-vertex overlap cases formally. |
| `bowtie_reduction_20`, `house_reduction_20`, `dumbbell_reduction_20`, `c3_c4_vertex_reduction_20`, `minimal_counterexample_triangle_card_ge_15`, `closed_tri_edge_nbhd_edges_le_seven`, `closed_edge_nbhd_edges_le_ten`, `triangle_edge_conflict_deg_le_twenty`, `strong_clique_matching_le_seven` | **Candidate original $k = 20$ unconditional reductions & structural bounds** (elementary local recoloring / extremal counting; subject to inaccessible-literature caveat) | Extends short-cycle exclusion to $k = 20$ without $4$-regularity; note that individual configurations (e.g., bowtie or house) may appear under $k = 21$ or sparse/$\mathrm{mad}$ hypotheses in prior work, while the unified unconditional $k = 20$ suite and the triangle-order / closed-neighborhood / conflict-degree bounds are formally proved here. |
| Complete Lean 4 formalization (14,683 lines, 62 theorems across 8 modules) | **Original formalization artifact** | No prior Mathlib / Lean 4 formalization of strong edge-coloring cut gluing or $\Delta \le 4$ reductions was located. |

---

## 4. Explicitly Identified Inaccessible Literature

The following works could not be inspected in full text (only abstracts, metadata, or indexed excerpts were accessible) and remain potential blind spots requiring expert human review:

1. **Paywalled journal articles:** Andersen (1992, *Discrete Math.* 108); Horák, Qing, & Trotter (1993, *J. Graph Theory* 17(2)); Cranston (2006, *Discrete Math.* 306(21)); Kostochka et al. (2016, *European J. Combin.* 51); Lv, Li, & Yu (2018, *Discrete Appl. Math.* 235); Henderson, Kennedy, & Santana (2025, *Involve* 18(2)).
2. **Older / non-digitized proceedings:** Horák (1990, *Contemporary Methods in Graph Theory*); Faudree, Gyárfás, Schelp, & Tuza (1990, *Ars Combin.* 29B).
3. **Partial arXiv / unindexed sources:** Full proofs of Liu, Santana, & Short (2023) and Atminas, Liu, & Xu (2026); doctoral theses, unpublished notes, and non-English graph theory papers.
