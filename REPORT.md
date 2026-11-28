# Investigation of Erdős Problem #149 ($\Delta = 4$ Case)

> **Historical Research Log Notice:** This document preserves the initial research log and computational exploration from the first phase of the project. For the finalized, publication-ready exposition (including the extremal gluing refinement $k \ge \Delta t + \Delta - 2$, pure simple-graph essential $5$-edge-connectivity, subgraph density, and complete Lean 4 formalization of all 45 theorems — including Part 4's $K_4, K_4^-, K_{3,3}, K_{2,4}, K_{2,3}$ reductions, which are now formally verified in `DenseSubgraphs.lean` and `K24K23.lean`), see [`note/strong_edge_coloring_gluing.pdf`](note/strong_edge_coloring_gluing.pdf), [`THEOREMS.md`](THEOREMS.md), and [`AUDIT.md`](AUDIT.md).

## Problem Statement

Erdős Problem #149 (the Erdős–Nešetřil Conjecture, 1985) asks whether every graph $G$ with maximum degree $\Delta$ admits a strong edge-coloring (every color class is an induced matching, i.e., a proper vertex coloring of the conflict graph $L(G)^2$) using at most $\frac{5}{4}\Delta^2$ colors for even $\Delta$. For $\Delta = 4$, the conjectured bound is $\chi'_s(G) \le 20$, which is tight for the $2$-vertex independent blowup of $C_5$ ($C_5 \boxtimes \overline{K_2}$, $10$ vertices, $20$ edges, $\omega(L(G)^2) = 20$). The best published general bound is $\chi'_s(G) \le 21$ by Mingfang Huang, Michael Santana, and Gexin Yu (*Strong Chromatic Index of Graphs With Maximum Degree Four*, *Electron. J. Combin.* 25(3), 2018, #P3.31; [arXiv:1806.07012](https://arxiv.org/abs/1806.07012)).

The full $\Delta = 4$ conjecture remains open ($20 \le \max_{\Delta \le 4} \chi'_s(G) \le 21$). Below we document both independent attacks—(1) a complete bottleneck audit of the published $21$-color proof together with new $20$-color replacement/extension lemmas and our strongest exact partial result, and (2) an extensive C++20 counterexample search across $>1.19 \times 10^6$ graphs.

---

## Attack 1: Proof Analysis, Bottleneck Audit, and New 20-Color Reductions

### 1.1 Exact Audit of Where Huang–Santana–Yu (2018) Needs the 21st Color

In a $4$-regular graph of girth $\ge 6$, every edge $e$ sees $|N(e)| = 24$ other edges in $L(G)^2$. A greedy coloring with $k$ colors requires $25 - k$ saved colors (uncolored neighbors in $N(e)$ plus color repetitions among colored neighbors): **savings $\ge 4$ for $k = 21$**, versus **savings $\ge 5$ for $k = 20$**. Every lemma in Huang–Santana–Yu (2018, [arXiv:1806.07012](https://arxiv.org/abs/1806.07012)) behaves at $k = 20$ as follows:

| HSY (2018) Component | Why $k = 21$ is used | Status at $k = 20$ |
| :--- | :--- | :--- |
| **Lemma 2.1 (`le1`)**: $G$ is $4$-regular | Deleting $v$ with $d(v)=3$ gives $\|A(u_i v)\| \ge k - 18 = 3$ at $k=21$. | **Blocks at $k=20$**: $\|A(u_i v)\| \ge 2$ for 3 edges. Fails SDR iff $A(u_1 v) = A(u_2 v) = A(u_3 v)$ of size $2$. Verified local freezing obstruction ([`proof/check_obstructions_and_k23.py`](proof/check_obstructions_and_k23.py)): all 9 edges $u_i x_{i,j}$ can be simultaneously frozen ($\|A\|=1$). |
| **Lemma 2.2 (`le21`)**: No edge cut of size $\le 3$ | Separates all $\le 9$ colors on $A$ from $\le 9$ colors on $B$ via $21 - 3 = 18 \ge 9 + 9$. | **REPLACED & STRENGTHENED**: Holds for all **nontrivial edge cuts of size $\le 4$** for all **$k \ge 19$** (and non-induced-matching $4$-cuts at $k \ge 18$). |
| **Lemma 5.1 (`lem:simple`)**: No multiple edges | Deleting one parallel edge leaves another between $u, v$ (no conflicts lost); $\|A(e)\| \ge k - 17$. | **Already works for $k \ge 18$** ($\|A(e)\| \ge 3$ at $k=20$). |
| **Lemma 5.2 (`lem:NoTriangle`)**: No triangles | Deleting $u_1 u_2 u_3$ gives $\|A\| \ge 6$ on $\mathcal{X}$ (6 edges) and $\ge 9$ on $\mathcal{Y}$ (3 edges). | **Blocks at $k=20$**: $\|A\| \ge 5$ on $\mathcal{X}$, $\|A\| \ge 8$ on $\mathcal{Y}$. We proved $\|\bigcup_{\mathcal{Y}} A(e)\| \ge 11 \ge 9$, so Hall fails *only* if all 6 edges of $\mathcal{X}$ share the exact same 5-set; all 18 boundary edges can be locally frozen ([`proof/check_obstructions_and_k23.py`](proof/check_obstructions_and_k23.py)). |
| **Lemma 5.3 (`lem:NoK_3,3`)**: No $K_{3,3}$ | Deleting $K_{3,3}$ gives $\|A\| \ge 9$ (6 edges) and $\ge 15$ (9 edges). | **REPLACED & LEAN-VERIFIED FOR $k=20$** (unconditionally, without assuming $4$-regularity or triangle-freeness). |
| **Lemma 5.4 (`lem:NoK_2,4`)**: No $K_{2,4}$ | Deleting $v_1, v_2$ gives $\|A\| \ge 7$ for 8 edges; uncoloring 2 edges uses $5+5 > 9$. | **REPLACED & LEAN-VERIFIED FOR $k=20$** (unconditionally, deleting all 6 vertices and using maximal independent sets in $H_{\mathcal{X}}$). |
| **Lemma 5.5 (`lem:NoK_2,3`)**: No $K_{2,3}$ | Deleting $v_1, v_2$ gives $\|A\| \ge 5$ for 6 edges in Case 2. | **REPLACED & LEAN-VERIFIED FOR $k=20$** (unconditionally, deleting all 5 vertices + auxiliary edge $z_1 z_2$ in Case 2). |
| **Lemma 5.6 (`lem:No4cycle`) & Lemma 2.3 (`le2`)**: No $C_4$, no $C_5$ | Deleting $C_4$ / $C_5$ gives $\|A\| \ge 6$ on $\mathcal{X}$, $\ge 9$ on $\mathcal{Y}$. | **Blocks at $k=20$**: gap of 2 in Case 1 of $C_4$ ($\|A\| \ge 5$ on $\mathcal{X}$, $\ge 8$ on $\mathcal{Y}$); note $C_5 \boxtimes \overline{K_2}$ reaches $\chi'_s = 20$ using $C_4$'s and $C_5$'s. |
| **Section 3 (`le3`)**: Greedy extension of sequence $S$ | **Critical percolation threshold = 4**: $e \in S - S_0$ needs $\ge 4$ uncolored edges behind it ($\le 20$ colored $< 21$). Because $\Delta = 4$, a saturated vertex $z'$ (4 edges in $S$) pulls all edges at its neighbors into $S$, trapping $F = E(L, G-L)$ on $A$. | **Structural wall at $k=20$**: Greedy requires threshold $5 > \Delta = 4$, which breaks the percolation cascade (Lemma 3.3 `le5` fails); keeping threshold $4$ leaves $\|A(e)\| \ge 0$ on every edge of $S - S_0$. |
| **Section 4 (`le40.1`–`thm:main`)**: Collaborative coloring of $G_L, G_R$ | Every extension sequence uses savings $= 4$ (4 uncolored edges or 4 repeated colors $1, 2, 3, d$ at the last edge). | **Structural wall at $k=20$**: Every extension order in Lemmas 4.1, 4.3, 4.4 and Theorem 1.2 has multiple edges with savings $= 4$ ($\|A(e)\| \ge 20 - 20 = 0$). |

---

### 1.2 Strongest Exact Partial Result Established

#### Theorem (20-Color Minimal Counterexample Reductions for $\Delta \le 4$)

Let $G$ be a counterexample to $\chi'_s(G) \le 20$ among finite loopless multigraphs with $\Delta(G) \le 4$ that minimizes $|V(G)| + |E(G)|$. Then:

1. **(Simple; holds for $k \ge 18$)** $G$ has no multiple edges.
2. **(Essential 5-Edge-Connected / Nontrivial $\le 4$-Edge-Cut Reduction; holds for $k \ge 19$, combinatorially & methodologically sharp at $k = 19$)** $G$ is connected and contains no nontrivial edge cut $F = E(V_1, V_2)$ of size $t \le 4$ (i.e., with $|V_1|, |V_2| \ge 2$). More generally, for any $k \ge 19$, if a loopless multigraph $G$ with $\Delta(G) \le 4$ has a nontrivial edge cut $F$ of size $t \le 4$ separating $V_1$ and $V_2$, and the contractions $G_1' = G / V_2$ and $G_2' = G / V_1$ (deleting loops, keeping parallel edges) satisfy $\chi'_s(G_1'), \chi'_s(G_2') \le k$, then $\chi'_s(G) \le k$.
3. **(Degree-3 Spacing; holds for $k = 20$)** $\delta(G) \ge 3$, no two vertices of degree $3$ lie at distance $\le 2$, and no vertex of degree $3$ lies in a $3$-cycle or $4$-cycle.
4. **(Forbidden Dense Subgraphs; unconditional, formally verified in Lean 4)** Without assuming $4$-regularity or triangle-freeness, $G$ contains neither $K_4$ nor $K_4^-$ (diamond) for all $k \ge 19$, and no induced $K_{3,3}$, $K_{2,4}$, or $K_{2,3}$ at $k = 20$.
5. **(Minimum Order; exhaustive C++20 computation for $k = 20$)** $|V(G)| \ge 12$.

#### Full Proof of Part 2 (Nontrivial $\le 4$-Edge-Cut Gluing Lemma for $k \ge 19$)

Let $F = E(V_1, V_2) = \{e_1, \dots, e_t\}$ with $1 \le t \le 4$ and $|V_1|, |V_2| \ge 2$, where $e_s = a_s b_s$ ($a_s \in V_1$, $b_s \in V_2$; endpoints need not be distinct). Form $G_1'$ from $G[V_1]$ by adding a vertex $z_1$ with edges $z_1 a_1, \dots, z_1 a_t$ (preserving multiplicity), and $G_2'$ from $G[V_2]$ by adding $z_2$ with edges $z_2 b_1, \dots, z_2 b_t$.

- **Size & degree check:** Both $G_1', G_2'$ are loopless multigraphs with $d_{G_1'}(z_1) = t \le 4$, $d_{G_1'}(v) = d_G(v) \le 4$ for $v \in V_1$ (similarly for $G_2'$), $|V(G_1')| = |V_1| + 1 \le |V(G)| - 1$, and $|E(G_1')| \le |E(G)|$, so $|V(G_i')| + |E(G_i')| < |V(G)| + |E(G)|$.
- **Color alignment:** By minimality (or hypothesis), $G_1'$ and $G_2'$ admit strong $k$-edge-colorings $\phi_1, \phi_2$ with $k \ge 19$. Since $z_1 a_1, \dots, z_1 a_t$ share $z_1$, they receive $t$ distinct colors; permute colors so $\phi_1(z_1 a_s) = \phi_2(z_2 b_s) = s$ for $s \in [t]$. Let $C = \{t+1, \dots, k\}$ with $M = |C| = k - t$. For each $s \in [t]$, let $A_s = U_{\phi_1}(a_s)$ (colors on edges of $G[V_1]$ incident to $a_s$) and $B_s = U_{\phi_2}(b_s)$ (colors on edges of $G[V_2]$ incident to $b_s$). Every edge of $G[V_1]$ incident to $a_s$ sees all $z_1 a_r$ ($r \in [t]$) in $G_1'$ via $a_s z_1$, so $A_s, B_s \subseteq C$, and since $a_s$ has at least one edge in $F$, $|A_s|, |B_s| \le 3$.
- **Hall matching on $C \times C$:** Define the bipartite graph $\mathcal{B}$ on $C_B \times C_A$ ($|C_B| = |C_A| = M$) with $(c_B, c_A) \in E(\mathcal{B})$ iff no $s \in [t]$ satisfies $c_B \in B_s$ and $c_A \in A_s$. A perfect matching $\pi: C_B \to C_A$ satisfies $\pi(B_s) \cap A_s = \emptyset$ for all $s \in [t]$. Let $\mu_B(c) = |\{s : c \in B_s\}|$ and $\mu_A(c') = |\{s : c' \in A_s\}|$, so $\sum_{c \in C_B} \mu_B(c) \le 3t \le 12$, $\sum_{c' \in C_A} \mu_A(c') \le 3t \le 12$, $\deg_{\mathcal{B}}(c) \ge M - 3\mu_B(c)$, and $\deg_{\mathcal{B}}(c') \ge M - 3\mu_A(c')$.
  Suppose some nonempty $S \subseteq C_B$ violates Hall's condition: $|N_{\mathcal{B}}(S)| \le |S| - 1$. Set $s = |S| \ge 1$ and $T = C_A \setminus N_{\mathcal{B}}(S)$, so $r = |T| \ge M - s + 1 \ge 1$ and $E_{\mathcal{B}}(S, T) = \emptyset$. Then every $c \in S$ has $M - 3\mu_B(c) \le M - r \implies \mu_B(c) \ge \lceil r/3 \rceil$, and every $c' \in T$ has $\mu_A(c') \ge \lceil s/3 \rceil$. Since $\mu_B(c), \mu_A(c') \le t \le 4$, we must have $s, r \le 3t \le 12$ and $s \lceil r/3 \rceil \le 3t$, $r \lceil s/3 \rceil \le 3t$.
  - For $t = 4$ and $k \ge 19$: $M = k - 4 \ge 15$, so $s + r \ge 16$. By symmetry assume $s \le r$, so $8 \le r \le 12$ and $s \ge 16 - r$:
    - $r \in \{10, 11, 12\} \implies \lceil r/3 \rceil = 4$ and $s \ge 4 \implies s \lceil r/3 \rceil \ge 16 > 12$, contradiction.
    - $r \in \{8, 9\} \implies \lceil r/3 \rceil = 3$ and $s \ge 7 \implies s \lceil r/3 \rceil \ge 21 > 12$, contradiction.
  - For $t \le 3$ and $k \ge 15$: $M = k - t \ge 12$, $s + r \ge 13$, $s \le r \le 9 \implies r \ge 7 \implies \lceil r/3 \rceil = 3$, $s \ge 4 \implies 3s \ge 12 > 9$, contradiction.
  Thus $\mathcal{B}$ has a perfect matching $\pi$.
- **Complete conflict check in $G$:** Define $\phi$ on $E(G)$ by $\phi|_{E(G[V_1])} = \phi_1$, $\phi|_{E(G[V_2])} = \pi \circ \phi_2$ (fixing $1,\dots,t$), and $\phi(e_s) = s$.
  - Two edges both in $E(G[V_1])$ (or both in $E(G[V_2])$): $G[V_i]$ is an induced subgraph of $G_i'$, so conflicts are preserved.
  - Two edges in $F$: distinct colors $1, \dots, t$.
  - $e_s = a_s b_s \in F$ (color $s$) and $f_1 \in E(G[V_1])$: $f_1$ sees $e_s$ in $G$ iff an endpoint of $f_1$ is in $\{a_s\} \cup (N_G(a_s) \cap V_1)$ or is some $a_r$ with $b_r = b_s$. In either case, $f_1$ sees $z_1 a_s$ in $G_1'$ (in the latter case via $a_r z_1$), so $\phi_1(f_1) \neq s$. Symmetrically for $f_2 \in E(G[V_2])$.
  - $f_1 \in E(G[V_1])$ and $f_2 \in E(G[V_2])$: since $V_1 \cap V_2 = \emptyset$, they see each other in $G$ iff some cut edge $e_s = a_s b_s$ connects an endpoint of $f_1$ to an endpoint of $f_2$, i.e., $\phi(f_1) \in A_s$ and $\phi(f_2) \in \pi(B_s)$, which are disjoint by construction.
- **Combinatorial sharpness at $k = 19$:** At $k = 18, t = 4$ ($M = 14$), taking $A_1, A_2, A_3, A_4$ pairwise disjoint $3$-sets (union $12$) and $B_1 = B_2 = B_3 = B_4 = \{1, 2, 3\}$ leaves only $14 - 12 = 2 < 3$ legal targets for $\{1, 2, 3\}$, so no gluing permutation $\pi$ exists. Verified computationally in [`proof/verify_4cut.py`](proof/verify_4cut.py) and across $1,200$ glued multigraphs (including repeated endpoints and internal edges) in [`proof/verify_gluing_conflicts.py`](proof/verify_gluing_conflicts.py).

#### Summary Proofs of Parts 1, 3, 4, 5

- **Part 1 (Simple):** Deleting one parallel edge $e = uv$ preserves another edge $uv$ (zero conflicts lost) and $|N_{G-e}(e)| \le 1 + 2 + 2 + 6 + 6 = 17 \implies |A(e)| \ge k - 17 \ge 1$ for $k \ge 18$.
- **Part 3 (Degree-3 Spacing):** Deleting $v$ ($G - v$ induced) gives $|A(uv)| \ge 20 - 15 = 5$ if $d(v) \le 2$. If $d(v) = 3$ with $N(v) = \{u_1, u_2, u_3\}$, every $u_i v$ sees $\le 18$ edges ($|A(u_i v)| \ge 2$). If another degree-$3$ vertex lies at distance $\le 2$ from $v$, or if $v$ lies in a $C_3$ or $C_4$, then at least one $u_i v$ sees $\le 17$ edges ($|A(u_i v)| \ge 3$), immediately satisfying Hall's condition for $\{u_1 v, u_2 v, u_3 v\}$. (This aligns with the $\text{mad} < 51/13 = (12\cdot 4 + 3)/13$ threshold of Lv–Li–Yu 2018.)
- **Part 4 ($K_4, K_4^-, K_{3,3}, K_{2,4}, K_{2,3}$):** All five dense-subgraph reductions are now completely proved and formally verified in Lean 4 (`DenseSubgraphs.lean`, `K24K23.lean`) and presented in full in [`note/strong_edge_coloring_gluing.pdf`](note/strong_edge_coloring_gluing.pdf) Section 5.2, with constructive Python tests in [`proof/verify_all_reductions.py`](proof/verify_all_reductions.py) and [`proof/check_obstructions_and_k23.py`](proof/check_obstructions_and_k23.py).
- **Part 5 ($|V(G)| \ge 12$):** Every simple graph with $\Delta \le 4$ on $n \le 10$ vertices has $|E| \le 20$ (trivially $20$-colorable). For $n = 11$: if $|E| \le 20$, trivial; if $|E| = 22$ ($4$-regular), all $1,004,719$ connected $4$-regular simple graphs with vertex-$0$ neighborhood canonicalization (covering $100\%$ of all $265$ isomorphism classes) were verified in [`search/exhaustive_n11.cpp`](search/exhaustive_n11.cpp) with $\max \text{DSATUR} = 17 \le 20$; if $|E| = 21$, the two degree-$3$ vertices $u, v$ are either nonadjacent (add $uv$ to embed in a $4$-regular graph on $11$ vertices, so $\chi'_s \le 17$) or adjacent (ruled out by Part 3).

---

## Attack 2: Systematic Counterexample Search

We searched for any graph $G$ with $\Delta(G) \le 4$ and $\chi(L(G)^2) \ge 21$ using C++20 solvers combining DSATUR, TabuCol, exact clique-broken DSATUR branch-and-bound, and exact maximum induced matching ($\alpha_{\text{ind}}(G)$) bounds. Every $20$-coloring found was verified edge-by-edge directly on $G$.

| Search Scope | Program | Exact Scope Covered | Graphs Tested | Max DSATUR / $\chi$ Found | Non-20-Colorable |
| :--- | :--- | :--- | ---: | :---: | :---: |
| **A. Exhaustive (0-loss) $n=5..11$** | [`search/exhaustive_n11.cpp`](search/exhaustive_n11.cpp) | **100% of connected $4$-regular simple graphs** on $n=5..11$ (all $1+1+2+6+16+59+265 = 350$ isomorphism classes, zero loss) | **1,040,468** | $20$ (uniquely $C_5 \boxtimes \overline{K_2}$ at $n=10$); $17$ at $n=11$ | **0** |
| **B. All $4$-regular circulants** | [`search/search_en4.cpp`](search/search_en4.cpp) | All connected $C_n(a, b)$ for $5 \le n \le 80$ | **16,824** | $20$ (uniquely $C_{10}(1,4) \cong C_5 \boxtimes \overline{K_2}$) | **0** |
| **C. Structured & High-Girth** | [`search/search_en4.cpp`](search/search_en4.cpp) | $(4,6)$-cage $PG(2,3)$ ($n=26$, girth $6$), line graphs $L(GP(n,k))$ ($5 \le n \le 25$), $279$ girth-$\ge 5$ & $14$ girth-$\ge 6$ $4$-regular graphs ($n=19..40$, incl. Robertson $(4,5)$-cage) | **423** | $14$ ($PG(2,3)$: $13$) | **0** |
| **D. SA 2-Switch Search (v1)** | [`search/search_en4.cpp`](search/search_en4.cpp) | $n \in \{11..26, 28, 30, 31, 32, 35, 40\}$, maximizing DSATUR + $\|E(L^2)\| - \alpha_{\text{ind}}$ | **43,977** | $19$ ($n=15$, $\alpha_{\text{ind}}=2$) | **0** |
| **E. Non-Abelian Cayley Graphs** | [`search/search_en4_v2.cpp`](search/search_en4_v2.cpp) | $4$-regular Cayley graphs of $D_3 \dots D_{35}$, $S_4$ ($n=24$), and $A_5$ ($n=60$) | **9,733** | $20$ | **0** |
| **F. $C_5 \boxtimes \overline{K_2}$ Perturbations & Gluings** | [`search/search_en4_v2.cpp`](search/search_en4_v2.cpp) | $2$- and $3$-copy rewired gluings ($n=20, 30$) and $1..6$ extra-vertex subquartic perturbations | **3,301** | $19$ | **0** |
| **G. Twisted Lifts & Odd-Cycle Chains** | [`search/search_en4_v3.cpp`](search/search_en4_v3.cpp) | Random $2,3,4,5$-lifts of $C_5 \boxtimes \overline{K_2}$, $K_5$, $K_{2,2,2}$, and $r \in \{3,5,7\}$ odd-cycle chains of $(C_5 \boxtimes \overline{K_2} - e)$ | **15,540** | $20$ | **0** |
| **H. Deep TabuCol-Guided SA** | [`search/deep_sa_search.cpp`](search/deep_sa_search.cpp) | $n \in \{12..22, 24, 25, 26, 30, 31\}$, directly probing $19$- and $20$-colorability via TabuCol | **69,065** | DSATUR $18$, TabuCol $\le 15$ | **0** |
| **TOTAL** | | | **1,199,331** | $\le 20$ | **0** |

**Key empirical finding:** Outside $C_5 \boxtimes \overline{K_2}$ itself, every single tested graph—including $24$-regular conflict graphs $L(G)^2$ of girth-$5$ and girth-$6$ cages ($n = 19, 26$), twisted lifts of $C_5 \boxtimes \overline{K_2}$, and $1,004,719$ connected $4$-regular graphs on $n=11$—was $20$-colorable (and almost all were $\le 17$-colorable).

---

## Literature Comparison & Exact Remaining Gap

- **What already appears in the literature:**
  - Huang, Santana, Yu (2018): $\chi'_s(G) \le 21$ for $\Delta \le 4$; minimal $21$-color counterexample is $4$-regular, simple, has no edge cut of size $\le 3$, and has girth $\ge 6$.
  - Bensmail, Bonamy, Hocquard (2015) and Lv, Li, Yu (2018): $\chi'_s(G) \le 20$ for $\Delta \le 4$ when $\text{mad}(G) < \frac{51}{13} \approx 3.923$.
  - Faudree et al. (1990): $\chi'_s(G) \le 4\Delta + 4 = 20$ for planar graphs with $\Delta \le 4$.
- **Exact steps still missing to resolve $\chi'_s(G) \le 20$ in full:**
  1. **Eliminating degree-$3$ vertices (or proving $\text{mad}(G) < 4 \implies \chi'_s(G) \le 20$):** Requires a non-local recoloring / Kempe-chain or discharging argument to break the locally frozen configuration where $A(u_1 v) = A(u_2 v) = A(u_3 v)$ of size $2$.
  2. **Eliminating $C_3, C_4, C_5$ at $k = 20$** (note that $C_4$ and $C_5$ occur in $C_5 \boxtimes \overline{K_2}$, so any $C_4/C_5$ reduction at $k = 20$ must exclude $C_5 \boxtimes \overline{K_2}$).
  3. **Replacing the percolation threshold $4 \to 5$ in HSY Sections 3–4:** Because $\Delta = 4 < 5$, greedy threshold-$5$ percolation fails in $4$-regular graphs; closing the gap from $21$ to $20$ on $4$-regular graphs of girth $\ge 6$ requires a fundamentally new argument beyond HSY's $L \cup M \cup R$ cascade.
