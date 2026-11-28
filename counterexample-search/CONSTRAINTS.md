# Phase 1: Formally Verified Search-Space Reduction (`CONSTRAINTS.md`)

Every mandatory restriction enforced by our exhaustive counterexample search is derived **strictly** from the formally verified Lean 4 theorems in [`../ErdosProof/`](../ErdosProof/) (45 top-level theorems, zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]`). No heuristic or unproven assumption is ever imposed as a mandatory restriction.

---

## 1. Unified Minimality Hypothesis

Let $G$ be a counterexample to $\chi'_s(G) \le 20$ among finite **simple** graphs with $\Delta(G) \le 4$ that minimizes $|V(G)| + |E(G)|$.

By [`exists_simple_noncolorable_subgraph_general`](../ErdosProof/ErdosProof/StructuralReductions.lean#L1105-L1114) (applied at $\Delta = 4$, $k = 20 \ge 2\Delta^2 - 4\Delta + 2 = 18$), any non-$20$-colorable finite loopless multigraph $H$ with $\Delta(H) \le 4$ contains a **simple** spanning subgraph $H'$ with $\Delta(H') \le 4$, $|V(H')| + |E(H')| \le |V(H)| + |E(H)|$, and $\neg H'.\mathrm{HasStrongColoring}(20)$. Consequently, $G$ is simultaneously minimal among **all finite loopless multigraphs** with $\Delta \le 4$, so every minimal-counterexample theorem in `ErdosProof` applies jointly to $G$.

---

## 2. Exact Mapping from Lean 4 Theorems to Computational Constraints

| ID | Computational Constraint | Exact Lean 4 Theorem(s) | Monotone During Generation? | Implementation |
| :--- | :--- | :--- | :---: | :--- |
| **C1** | Simple graph, $\Delta(G) \le 4$ | `minimal_counterexample_simple_18` (`StructuralReductions.lean:414`) | Yes | `SmallGraph`, `can_add_edge_diamond_k23` |
| **C2** | Minimum degree $\delta(G) \ge 3$ ($\deg(v) \in \{3, 4\}$) | `minimal_counterexample_min_deg_three` (`StructuralReductions.lean:1249`) | Target degree sequence | `target_deg[u] ∈ {3, 4}` |
| **C3** | Diamond-free ($K_4^-$-free) & $K_4$-free: $\forall u \sim v,\; |N(u) \cap N(v)| \le 1$ | `minimal_counterexample_no_diamond_19`, `minimal_counterexample_no_k4_19` (`K24K23.lean:3648,3671`) | **Yes (hereditary)** | `can_add_edge_diamond_k23` |
| **C4** | No $K_{2,3}$ subgraph (induced or non-induced), hence no $K_{2,4}$ or $K_{3,3}$: $\forall u \neq v,\; |N(u) \cap N(v)| \le 2$ | `minimal_counterexample_no_k23_20`, `minimal_counterexample_no_k24_20`, `minimal_counterexample_no_k33_20` + C3 (`K24K23.lean:3690,3711,3734`) | **Yes (hereditary)** | `can_add_edge_diamond_k23` |
| **C5** | For every degree-$3$ vertex $v_0$ and every incident edge $e^* = v_0 u$, $|\{f \in E(G - v_0) : \mathrm{Conflict}_G(e^*, f)\}| \ge 18$ | `deg_three_extension_20` (`StructuralReductions.lean:704`), plus `minimal_counterexample_no_adj_deg_three_20`, `minimal_counterexample_no_dist2_deg_three_20`, `deg_three_in_triangle_20`, `deg_three_in_four_cycle_20` | **Yes** (structural consequences are hereditary for fixed $V_3$) | `can_add_edge_deg3_monotone` + `check_deg3_extension_exact` |
| **C6** | Connected and essentially $5$-edge-connected ($\forall S,\; 2 \le |S| \le n-2 \implies |E(S, S^c)| \ge 5$) | `minimal_simple_counterexample_no_nontrivial_4cut_19` (`StructuralReductions.lean:1163`), `subgraph_density_of_cut_ge_five` (`StructuralReductions.lean:1201`) | Checked exactly at completion via max-flow | `is_essentially_5_edge_connected` |
| **C7** | Edge count $|E(G)| \ge 21$ | Trivial: distinct colors on $\le 20$ edges form a valid strong $20$-coloring | Checked directly | Automatic for $n \ge 11$ ($4$-reg) and $n \ge 14$ (deg-$3$) |

---

## 3. Rigorous Validation of Derived Equivalences

Every computational shortcut used in our generator was independently proved equivalent to its source Lean 4 theorem and cross-validated against brute-force definitions in both C++ (`src/test_suite.cpp`) and Python (`scripts/validate_constraints.py`):

### 3.1 Equivalence of C3 + C4 with Common-Neighborhood Bounds
- **Diamond-free $\iff$ $\forall u \sim v,\; |N(u) \cap N(v)| \le 1$:** A $K_4^-$ subgraph $\{u, v, w_1, w_2\}$ with $u \sim v$ exists iff adjacent vertices $u, v$ have two distinct common neighbors $w_1, w_2$.
- **Given C3 (diamond-free), no induced $K_{2,3}$ $\iff$ $\forall a_1 \neq a_2,\; |N(a_1) \cap N(a_2)| \le 2$:**
  - $(\Leftarrow)$ Immediate, since an induced $K_{2,3}$ has $|N(a_1) \cap N(a_2)| \ge 3$.
  - $(\Rightarrow)$ Suppose $a_1 \neq a_2$ have $\ge 3$ common neighbors $u_1, u_2, u_3$. If $a_1 \sim a_2$, then $\{a_1, a_2, u_1, u_2\}$ is a diamond (contradicting C3). If $u_i \sim u_j$ for some $i \neq j$, then $\{u_i, u_j, a_1, a_2\}$ is a diamond (contradicting C3). Otherwise $\{a_1, a_2\}$ and $\{u_1, u_2, u_3\}$ are independent sets, forming an induced $K_{2,3}$ (contradicting `minimal_counterexample_no_k23_20`).
  - Furthermore, $|N(a_1) \cap N(a_2)| \le 2$ automatically implies absence of $K_{2,4}$ and $K_{3,3}$ (induced or non-induced).

### 3.2 Exact Structural Consequences of `deg_three_extension_20` (C5)
In `StructuralReductions.lean`, `deg_v0_conflict_cover` and `deg_v0_conflict_card_le` show that for any degree-$3$ vertex $v_0$ and incident edge $e^* = v_0 u$, every edge of $G - v_0$ conflicting with $e^*$ lies in $E_u \cup E_{\text{other}} \cup E_{\text{dist2}}$, whose size is at most $3 + 6 + 9 = 18$. Requiring $|\{f \in E(G - v_0) : \mathrm{Conflict}_G(e^*, f)\}| \ge 18$ for all three incident edges $e^*$ of $v_0$ holds **if and only if** simultaneously:
1. All three neighbors $N_1(v_0) = \{u_1, u_2, u_3\}$ have degree $4$ and form an independent set (no $C_3$ containing $v_0$).
2. The three sets $N(u_i) \setminus \{v_0\}$ ($i = 1, 2, 3$) are pairwise disjoint, disjoint from $\{v_0\} \cup N_1(v_0)$ (no $C_4$ containing $v_0$), and every one of these $9$ distance-$2$ vertices $N_2(v_0)$ has degree $4$.
3. For each $i \in \{1, 2, 3\}$, the $3$ vertices of $N(u_i) \setminus \{v_0\}$ form an independent set (no triangle containing any neighbor $u_i$ of $v_0$, since an edge $w_1 w_2$ inside $N(u_i) \setminus \{v_0\}$ would be double-counted in $E_{\text{dist2}}$, dropping the conflict count to $\le 17$).

**Immediate Corollaries on the Number $n_3$ of Degree-$3$ Vertices:**
- By the handshaking lemma, $4n - n_3 = 2|E(G)|$, so **$n_3$ must be even**.
- If $n_3 \ge 1$, the closed $2$-ball $B_2(v_0) = \{v_0\} \cup N_1(v_0) \cup N_2(v_0)$ is a tree of $1 + 3 + 9 = 13$ distinct vertices in which all $12$ vertices of $N_1(v_0) \cup N_2(v_0)$ have degree $4$. Hence $n - n_3 \ge 12$, i.e., **$n_3 \le n - 12$**.
- Since any two distinct degree-$3$ vertices have distance $\ge 3$, their closed neighborhoods $N[v]$ ($|N[v]| = 4$) are pairwise disjoint, hence **$4 n_3 \le n$**.
- **Consequence for $n \le 13$:** Since $n_3$ is even and $n_3 \le n - 12 \le 1$, **$n_3 = 0$ is forced for every minimal counterexample with $n \le 13$**. Degree-$3$ vertices first become feasible at $n = 14$ ($n_3 = 2$), and $n_3 = 4$ first becomes feasible at $n = 16$.

### 3.3 Exact Partition of Diamond-Free $4$-Regular Graphs into 3 Disjoint Cases
In any diamond-free $4$-regular graph $G$, every edge lies in at most $1$ triangle, so every vertex $v$ lies in $t(v) \in \{0, 1, 2\}$ triangles. Partitioning by $t_{\max}(G) = \max_{v \in V} t(v) \in \{0, 1, 2\}$ and labeling a vertex achieving $t_{\max}$ as vertex $0$:
- **$t_{\max} = 0$ (triangle-free):** $G$ has no triangles (`adj[u] & adj[v] == 0`); $N(0) = \{1,2,3,4\}$, $N(1) = \{0,5,6,7\}$, and by C4 ($|N(1) \cap N(2)| \le 2$ with $0 \in N(1) \cap N(2)$), $|N(2) \cap \{5,6,7\}| \in \{0, 1\}$, fixing $N(2)$ to either $\{0,5,8,9\}$ or $\{0,8,9,10\}$.
- **$t_{\max} = 1$ (vertex-disjoint triangles):** No vertex lies in $2$ triangles; $N(0) = \{1,2,3,4\}$ with $1 \sim 2$, $N(1) = \{0,2,5,6\}$, $N(2) = \{0,1,7,8\}$.
- **$t_{\max} = 2$ (bowtie at $0$):** $N(0) = \{1,2,3,4\}$ with $1 \sim 2, 3 \sim 4$, $N(1) = \{0,2,5,6\}$, $N(2) = \{0,1,7,8\}$.

This partition is **100% complete** (zero missing isomorphism classes), independently verified against unconstrained OEIS A006820 enumeration across all $n = 5..12$.

### 3.4 Exact Essential $5$-Edge-Connectivity Test (C6)
Given $\delta(G) \ge 3$ and connectivity:
1. Check $3$-edge-connectivity ($\lambda(0, v) \ge 3$ for all $v \neq 0$). Any cut of size $\le 2$ is automatically nontrivial since $\delta(G) \ge 3$.
2. Once $3$-edge-connected, any nontrivial cut $S$ ($2 \le |S| \le n - 2$) of size $\le 4$ with $0 \in S$ must contain an edge $e_1 = (0, u)$ inside $S$ (else moving $0$ to $S^c$ produces a nonempty proper cut of size $\le 4 - \deg(0) \le 1 < 3$) and an edge $e_2 = (x, y)$ inside $S^c$ (else $|E(S, S^c)| = \sum_{w \in S^c} \deg(w) \ge 3|S^c| \ge 6$). Conversely, any disjoint $e_1 = (0, u)$ and $e_2 = (x, y)$ with $\lambda(\{0, u\}, \{x, y\}) \le 4$ witnesses a nontrivial $\le 4$-cut.

### 3.5 Why `ImprovedGluing.lean` Does Not Forbid $5$-Cuts at $k = 20$
`ImprovedGluing.lean` proves gluing at $k \ge \Delta t + \Delta - 2$. For $\Delta = 4, t = 4$ this gives $k \ge 18$ (already superseded at $k = 20$ by `FourCutGluing.lean` at $k \ge 19$). For $\Delta = 4, t = 5$, $\Delta t + \Delta - 2 = 22 > 20$, so $5$-cuts are **not** forbidden at $k = 20$ and are explicitly permitted by our search.

---

## 4. Quantified Search-Space Reduction ($5 \le n \le 16$, $4$-Regular)

| $n$ | Total Connected $4$-Regular (OEIS A006820) | Eligible Unique Classes (C1–C6) | Isomorphism-Class Reduction |
| --: | ----------------------------------------: | ------------------------------: | --------------------------: |
| 5 | 1 | 0 | **100.00%** |
| 6 | 1 | 0 | **100.00%** |
| 7 | 2 | 0 | **100.00%** |
| 8 | 6 | 0 | **100.00%** |
| 9 | 16 | 1 | **93.75%** |
| 10 | 59 | 2 | **96.61%** |
| 11 | 265 | 2 | **99.25%** |
| 12 | 1,544 | 40 | **97.41%** |
| 13 | 10,778 | 281 | **97.39%** |
| 14 | 88,168 | 2,955 | **96.65%** |
| 15 | 805,491 | 35,461 | **95.60%** |
| 16 | 8,037,418 | 455,086 | **94.34%** |
| **Total ($5..16$)** | **8,943,749** | **493,828** | **94.48%** |

In addition, for graphs containing degree-$3$ vertices ($n_3 \ge 2$), constraints C1–C6 reduce the space to **0** graphs for $n \le 13$, **3** unique graphs at $n = 14$, **18** at $n = 15$, **787** at $n = 16$, **28,313** at $n = 17$, and **961,387** at $n = 18$.
