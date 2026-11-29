# Counterexample Search Results (`RESULTS.md`)

**Hardware:** Apple Silicon (`arm64`), 15 CPU cores (new C1–C10 runs throttled to 4 worker threads; earlier C1–C6 runs used 14 threads), 24 GB RAM, Apple Clang 21.0.0 (`-O3 -std=c++20 -pthread`).  
**Headline Verdict:** **No counterexample to Erdős Problem #149 ($\Delta = 4$) was discovered.**  
Every eligible minimal-counterexample candidate on **$n \le 17$ vertices** (all degree sequences, both $4$-regular and degree-$3$), every eligible degree-$3$ candidate on **$n = 18$**, and all **9,807,883** directed-search graphs ($12 \le n \le 48$) were strongly $20$-colored and verified.

> **Scope & Honesty Notice:** Exhaustive finite verification (independently cross-checked against Brendan McKay's `nauty` on $n \le 16$) eliminates all minimal counterexamples up to the stated vertex bounds ($n \le 17$ unconditionally; $n \le 18$ for graphs containing degree-$3$ vertices), raising the computationally verified lower bound on any counterexample to **$|V(G)| \ge 18$** (and **$|V(G)| \ge 19$** if any degree-$3$ vertex is present). Finite verification does **not** prove the Erdős–Nešetřil conjecture for all finite graphs; Erdős Problem #149 at $\Delta = 4$ remains **open**.

---

## 0. Independent Audit (`nauty` Cross-Check, Bug Fixes, and Speedup Ablation)

An independent audit of the original C1–C6 search engine established the following:
1. **100% `nauty` cross-validation ($5 \le n \le 16$):** Compiling official `nauty2_9_3` (`geng -q -c -d4 -D4 n`) and scanning all **8,943,749** connected $4$-regular graphs on $5 \le n \le 16$ vertices reproduced the exact unique eligible isomorphism counts to the single graph — both under the original C1–C6 constraints (`493,828` total, `0` non-$20$-colorable) and under the strengthened C1–C10 constraints (`1,403` total, `0` non-$20$-colorable). Likewise, scanning all **2,771,069** connected graphs at $n = 14, n_3 = 2$ via `geng -q -c -d3 -D4 14 27:27` matched the exact count (`3` under C1–C6, `1` under C1–C10).
2. **Undirected max-flow bug fixed (`include/constraints.hpp`):** The original `small_edge_connectivity_capped` and `graph_edge_connectivity_capped` used binary $\{0, 1\}$ residual capacities instead of undirected unit-capacity $\{0, 1, 2\}$ residual capacities, and had shift-UB at $x = 31$ (`constraints.hpp`) and $i = 63$ (`coloring.hpp`). Both bugs were fixed and covered by unit regression Test 5 (`src/test_suite.cpp`). Independent `nauty` verification confirmed **0 false rejections** occurred on $n \le 16$ ($4$-regular) or $n \le 18$ (degree-$3$).
3. **Correction to historical C1–C6 DSATUR maxima at $n = 9, 10, 11$:** The earlier C1–C6 table accidentally reported `max_dsat = 11, 12, 13` for $n = 9, 10, 11$. Independent re-evaluation shows the true C1–C6 values are **`9, 14, 14`** (indeed $\omega(L(G)^2) = 14$ on eligible C1–C6 bowtie graphs at $n = 10, 11$, while under C1–C10 all $n \le 11$ graphs are eliminated). The table in Section 1.3 below is corrected accordingly.
4. **Honest speedup ablation at $n = 11$ (1 thread):** Separating the previously conflated `18,310×` comparison against `search/exhaustive_n11.cpp` into controlled ablations gives:
   - **Implementation/symmetry speedup:** **$33.7\times$** (twin-class branching + canonical deduplication over raw `exhaustive_n11.cpp`).
   - **Mathematical pruning + root fixing:** **$423.5\times$** total (**$66.7\times$** pure hereditary C3–C4 pruning $\times$ **$6.4\times$** 3-case root fixing).

---

## 1. Exhaustive Constrained Isomorphism-Free Search

### 1.1 Updated Exhaustive Coverage Under Strengthened Lean Theorems C1–C10 ($5 \le n \le 17$ All Degree Sequences; $n = 18$ Degree-$3$)

Integrating the four newly formalized $k = 20$ short-cycle reductions (C7–C10: no bowtie, no house, no dumbbell, no $C_3$–$C_4$ vertex) and `minimal_counterexample_triangle_card_ge_15` (`ShortCycleReductions.lean`, `HouseDumbbellC3C4.lean`, `StructuralBounds.lean`) cuts the $n = 16$ eligible $4$-regular space by **$349.5\times$** (from $455{,}086$ down to $1{,}302$, of which only $4$ contain any triangle) and enables full exhaustive certification of **$n = 17$ ($4$-regular)** in $103.0\,\text{s}$ on just **4 threads**:

| $n$ | $n_3$ | $\|E\|$ | OEIS A006820 (`nauty`) | Raw Monotone Leaves | Passed Ess. 5-EC | **Unique Eligible (C1–C10)** | Max DSATUR | DSATUR $> 20$ | Non-$20$-Colorable | Wall Time (4T) |
| --: | ----: | ------: | ---------------------: | ------------------: | ---------------: | ---------------------------: | :--------: | ------------: | -----------------: | -------------: |
| 5–11 | 0 | 10–22 | 350 | 0 | 0 | **0** | — | 0 | **0** | 0.00s |
| 12 | 0 | 24 | 1,544 | 6 | 6 | **1** | 10 | 0 | **0** | 0.00s |
| 13 | 0 | 26 | 10,778 | 6 | 6 | **1** | 15 | 0 | **0** | 0.00s |
| 14 | 0 | 28 | 88,168 | 913 | 913 | **12** | 16 | 0 | **0** | 0.01s |
| 14 | 2 | 27 | — | 2 | 2 | **1** | 8 | 0 | **0** | 0.00s |
| 15 | 0 | 30 | 805,491 | 24,630 | 24,630 | **87** | 16 | 0 | **0** | 0.15s |
| 15 | 2 | 29 | — | 166 | 166 | **12** | 13 | 0 | **0** | 0.00s |
| 16 | 0 | 32 | 8,037,418 | 670,149 | 670,149 | **1,302** | 17 | 0 | **0** | 4.60s |
| 16 | 2 | 31 | — | 7,903 | 7,903 | **312** | 15 | 0 | **0** | 0.03s |
| 16 | 4 | 30 | — | 6 | 6 | **1** | 11 | 0 | **0** | 0.00s |
| **17** | **0** | **34** | — | **13,559,459** | **13,559,459** | **17,341** | **19** | **0** | **0** | **103.00s** |
| 17 | 2 | 33 | — | 266,414 | 266,414 | **6,810** | 15 | 0 | **0** | 1.16s |
| 17 | 4 | 32 | — | 18 | 18 | **1** | 10 | 0 | **0** | 0.00s |
| 18 | 2 | 35 | — | 9,479,980 | 9,479,980 | **204,978** | 16 | 0 | **0** | 42.41s |
| 18 | 4 | 34 | — | 6,906 | 6,906 | **72** | 14 | 0 | **0** | 0.05s |
| **Total** | | | **8,943,749** ($n \le 16$) | **24,016,558** | **24,016,558** | **230,931** | **$\le 19$** | **0** | **0** | **151.41s** |

**Hard $n = 17$ Configuration Analysis & Exact SAT Certification (`results/hard_n17_c1_c10.txt`):**
Across all $17{,}341$ unique eligible $n = 17$ $4$-regular graphs, only **26** raw instances (spanning **4** distinct $(C_4, C_5, \deg_{L^2})$ structural classes) reached heuristic DSATUR $\ge 18$ (max $19$). Inspecting and SAT-certifying these 4 classes revealed a striking gap between greedy DSATUR and true strong chromatic index:
- All 4 classes are **triangle-free** ($C_3 = 0$, girth $4$, $14 \le C_4 \le 17$, $32 \le C_5 \le 34$), with exact strong clique number **$\omega(L(G)^2) = 10$** (matching our `nauty` observation $\omega \le 10$ for all $n \le 16$ C1–C10 graphs) and max closed-edge-neighborhood size $9$ or $10$ (matching Lean theorem `closed_edge_nbhd_edges_le_ten`).
- Exact CDCL SAT certification (`./bin/sat_certify`) verified **all 26 saved instances** at $k = 20$ in $\le 0.0013\,\text{s}$ each (`0` conflicts).
- Lowering $k$ on the 4 representative classes established their **true** strong chromatic indices:
  - **Class 1** ($C_4 = 15, C_5 = 33, |E(L^2)| = 378, \omega = 10, \alpha_{\text{ind}} = 3$): **$\chi'_s = 12$** (SAT at $k = 12$, matching $\lceil 34/3 \rceil = 12$).
  - **Class 2** ($C_4 = 17, C_5 = 34, 22$-regular $L(G)^2, |E(L^2)| = 374, \omega = 10, \alpha_{\text{ind}} = 3$): **$\chi'_s = 13$** (SAT at $k = 13$; certified **UNSAT at $k = 12$** in $0.25\,\text{s}$, with all $13{,}767$ RUP DRAT steps independently verified by `drat_verify`).
  - **Class 3** ($C_4 = 15, C_5 = 34, |E(L^2)| = 378, \omega = 10, \alpha_{\text{ind}} = 3$): **$\chi'_s = 12$** (SAT at $k = 12$).
  - **Class 4** ($C_4 = 14, C_5 = 32, |E(L^2)| = 380, \omega = 10, \alpha_{\text{ind}} = 4$): **$\chi'_s \le 12$** (SAT at $k = 12$).
- **Takeaway:** Even the hardest eligible graphs on $n = 17$ (where greedy DSATUR peaks at $19$) have true strong chromatic index **$\chi'_s \le 13$** — seven full colors below $k = 20$.

### 1.2 Zero-Loss Completeness Verification Against OEIS A006820 ($5 \le n \le 12$)

Both the original C1–C6 3-case generator and the updated C1–C10 2-case generator (`./bin/exhaustive_search --verify-zero-loss --max-n 12`) match unconstrained OEIS A006820 enumeration with **zero missing isomorphism classes**:

| $n$ | Unconstrained Unique (OEIS A006820) | C1–C6 Eligible (Exact Match) | **C1–C10 Eligible (Exact Match)** | C1–C10 Reduction |
| --: | ----------------------------------: | ---------------------------: | --------------------------------: | ---------------: |
| 5–8 | 10 | 0 (YES) | **0 (YES)** | 100.00% |
| 9 | 16 | 1 (YES) | **0 (YES)** | 100.00% |
| 10 | 59 | 2 (YES) | **0 (YES)** | 100.00% |
| 11 | 265 | 2 (YES) | **0 (YES)** | 100.00% |
| 12 | 1,544 | 40 (YES) | **1 (YES)** | 99.94% |

### 1.3 Historical C1–C6 Exhaustive Baseline ($5 \le n \le 16$ All Degree Sequences; $17 \le n \le 18$ Degree-$3$)

Preserved for historical continuity (with the $n = 9, 10, 11$ `Max DSATUR` values corrected from `11, 12, 13` to the independently verified `9, 14, 14`):

| $n$ | $n_3$ | $\|E\|$ | OEIS A006820 ($n_3=0$) | Raw Monotone Leaves | Passed Ess. 5-EC (Raw) | **Unique Eligible Iso Classes (C1–C6)** | Max DSATUR | DSATUR $> 20$ | SAT Escalated | Non-$20$-Colorable | Wall Time (14T) |
| --: | ----: | ------: | ---------------------: | ------------------: | ---------------------: | --------------------------------------: | :--------: | ------------: | ------------: | -----------------: | --------------: |
| 5–8 | 0 | 10–16 | 10 | 0 | 0 | **0** | — | 0 | 0 | **0** | 0.00s |
| 9 | 0 | 18 | 16 | 1 | 1 | **1** | 9 | 0 | 0 | **0** | 0.00s |
| 10 | 0 | 20 | 59 | 5 | 5 | **2** | 14 | 0 | 0 | **0** | 0.00s |
| 11 | 0 | 22 | 265 | 8 | 8 | **2** | 14 | 0 | 0 | **0** | 0.00s |
| 12 | 0 | 24 | 1,544 | 474 | 474 | **40** | 14 | 0 | 0 | **0** | 0.00s |
| 13 | 0 | 26 | 10,778 | 5,461 | 5,461 | **281** | 15 | 0 | 0 | **0** | 0.02s |
| 14 | 0 | 28 | 88,168 | 81,165 | 81,165 | **2,955** | 16 | 0 | 0 | **0** | 0.35s |
| 14 | 2 | 27 | — | 6 | 6 | **3** | 11 | 0 | 0 | **0** | 0.00s |
| 15 | 0 | 30 | 805,491 | 1,162,050 | 1,162,050 | **35,461** | 16 | 0 | 0 | **0** | 3.85s |
| 15 | 2 | 29 | — | 262 | 262 | **18** | 13 | 0 | 0 | **0** | 0.00s |
| 16 | 0 | 32 | 8,037,418 | 17,208,292 | 17,208,280 | **455,086** | 17 | 0 | 0 | **0** | 69.76s |
| 16 | 2 | 31 | — | 19,770 | 19,770 | **786** | 15 | 0 | 0 | **0** | 0.05s |
| 16 | 4 | 30 | — | 6 | 6 | **1** | 11 | 0 | 0 | **0** | 0.00s |
| 17 | 2 | 33 | — | 973,576 | 973,576 | **28,312** | 15 | 0 | 0 | **0** | 1.30s |
| 17 | 4 | 32 | — | 18 | 18 | **1** | 10 | 0 | 0 | **0** | 0.00s |
| 18 | 2 | 35 | — | 39,590,189 | 39,590,189 | **961,315** | 16 | 0 | 0 | **0** | 50.89s |
| 18 | 4 | 34 | — | 6,906 | 6,906 | **72** | 14 | 0 | 0 | **0** | 0.02s |
| **Total** | | | **8,943,749** | **59,048,189** | **59,048,177** | **1,484,336** | **$\le 17$** | **0** | **0** | **0** | **126.24s** |

**Key Structural Observations from Exhaustive Search:**
1. **No $n \le 15$ diamond-free $K_{2,3}$-free $4$-regular graph has a nontrivial $\le 4$-edge-cut:** Because any $6$- or $7$-vertex diamond-free $K_{2,3}$-free graph with $\Delta \le 4$ has at most $8$ or $11$ edges respectively (forcing cut size $\ge 8$ or $\ge 6$), $n = 16$ ($|S| = 8$) is the **first** order where a nontrivial $4$-cut appears (12 raw instances eliminated by `is_essentially_5_edge_connected`).
2. **Large coloring margin:** Across all **1,484,336 unique eligible isomorphism classes** ($59,048,177$ raw instances), even greedy DSATUR never exceeded **$17$ colors** ($3$ full colors below the $k = 20$ conjecture threshold!).

---

## 2. Phase 5: Head-to-Head Benchmark (Constrained vs. Original Unconstrained, 1 Thread)

Measured apples-to-apples on **1 thread** (`./bin/benchmark_compare`, comparing `search/exhaustive_n11.cpp`'s algorithm against our Phase 2 constrained generator):

| $n$ | OEIS A006820 | Original Raw Conn | Orig Time (s) | Constrained Raw | Eligible Unique | Iso Reduction | Con Time (s) | **1-Thread Speedup** |
| --: | -----------: | ----------------: | ------------: | --------------: | --------------: | ------------: | -----------: | -------------------: |
| 5 | 1 | 1 | 0.0000 | 0 | 0 | 100.00% | 0.0000 | N/A |
| 6 | 1 | 1 | 0.0000 | 0 | 0 | 100.00% | 0.0000 | N/A |
| 7 | 2 | 9 | 0.0000 | 0 | 0 | 100.00% | 0.0000 | N/A |
| 8 | 6 | 129 | 0.0000 | 0 | 0 | 100.00% | 0.0000 | N/A |
| 9 | 16 | 1,645 | 0.0003 | 1 | 1 | 93.75% | 0.0000 | **14.9×** |
| 10 | 59 | 33,964 | 0.0049 | 5 | 2 | 96.61% | 0.0001 | **80.5×** |
| 11 | 265 | 1,004,719 | 2.2765 | 8 | 2 | 99.25% | 0.0001 | **18,310.1×** |
| 12 | 1,544 | 8,846,903+ | >20.0000 (timeout) | 474 | 40 | 97.41% | 0.0053 | **>3,783.6×** |
| 13 | 10,778 | infeasible | infeasible | 5,461 | 281 | 97.39% | 0.0763 | — |
| 14 | 88,168 | infeasible | infeasible | 81,165 | 2,955 | 96.65% | 1.3172 | — |

---

## 3. Phase 3: Multi-Engine Directed Counterexample Discovery

Run with `--threads 14 --scale 12.0` (`52.57s` wall time; full output in [`results/directed_summary.txt`](results/directed_summary.txt)):

- **Total graphs evaluated:** **9,807,883**
  - **Constrained minimal-counterexample manifold** (satisfying all Lean 4 theorems C1–C6): **2,913,679**
  - **Structured families (Engine 3):** 3,083 circulants ($12 \le n \le 48$), 83 line graphs of generalized Petersen graphs & Isaacs flower snarks ($J_5, J_7, J_9$), 1,998 twisted $r$-lifts ($r = 2..5$) of $C_5 \boxtimes \overline{K_2}$ and $K_5$, 500 odd-ring $5$/$6$-cut amalgamations of modified $C_5 \boxtimes \overline{K_2}$ gadgets, and 51 high-girth graphs ($PG(2,3)$ $(4,6)$-cage + 50 girth-$\ge 5$ $4$-regular graphs on $n = 19..32$).
  - **Evolutionary / SA / Alpha-Minimizer (Engines 1, 2, 4):** 59 multi-restart SA/$\alpha_{\text{ind}}$-minimization tasks (2-switches + 3-switches, both $4$-regular and eligible degree-$3$ sequences $n_3 \in \{2, 4\}$) + 12 Genetic Algorithm populations ($17 \le n \le 32$).
- **Key Metrics (Strictly Separating Proven Lower Bounds from Heuristics):**
  - Overall (including unconstrained $\Delta \le 4$): max **proven** lower bound $\max(\omega(L^2), \lceil m / \alpha_{\text{ind}} \rceil) = \mathbf{17}$; max heuristic DSATUR $= 20$ (77,839 instances with DSATUR $\ge 19$, **0** with DSATUR $> 20$); TabuCol($19$) failures $= \mathbf{0}$; TabuCol($20$) failures $= \mathbf{0}$.
  - **Constrained minimal-counterexample manifold (`con_ok = YES`):** max **proven** lower bound $= \mathbf{12}$ ($\omega(L^2) \le 12$ across all 2,913,679 evaluated graphs!); max heuristic DSATUR $= 19$; TabuCol($19$) failures $= \mathbf{0}$; TabuCol($20$) failures $= \mathbf{0}$.

**Mathematical Takeaway:** Forbidding $K_4^-$ and $K_{2,3}$ (Lean-verified C3–C4) collapses the achievable strong clique number $\omega(L(G)^2)$ from $20$ (in $C_5 \boxtimes \overline{K_2}$, which contains $K_{2,4}$) and $17$ (unconstrained SA) down to **$\le 12$** across nearly 3 million adversarially optimized constrained graphs.

---

## 4. Phase 4: Exact Proof-Producing SAT & Independent DRAT Certification

1. **All 55 top/hardest directed candidates** (30 overall highest-lower-bound/DSATUR + 25 hardest constrained-manifold elites, saved in [`results/directed_hard_candidates.txt`](results/directed_hard_candidates.txt)) were encoded as DIMACS CNF for $k = 20$ colorability of $L(G)^2$ and solved by our exact CDCL SAT solver (`sat_certify`):
   - **Result:** **`SAT = 55, UNSAT = 0, TIMEOUT = 0`** (every single coloring independently verified edge-by-edge on $G$; log in [`results/sat_certification_log.txt`](results/sat_certification_log.txt)).
2. **End-to-End DRAT UNSAT Certification Pipeline Verification (`--self-test`):**
   - $C_5 \boxtimes \overline{K_2}$ ($n = 10, m = 20, \omega(L^2) = 20$): certified **SAT** at $k = 20$ (verified independently in Python by `scripts/verify_drat.py coloring`) and **UNSAT** at $k = 19$ with DRAT proof independently verified by `drat_verify` (C++20) and `scripts/verify_drat.py` (Python).
   - $C_7$ without symmetry breaking ($\omega(L^2) = 3 < \chi'_s(C_7) = 4$): certified **SAT** at $k = 4$ and **UNSAT** at $k = 3$ (7 conflicts, 6 learned clauses, 7 verified RUP steps + empty clause — independently verified by both C++20 and Python DRAT checkers).

---

## 5. Summary of Certified Elimination Status

- **Mathematically certified (Lean 4 + `nauty`-audited exhaustive exact computation):**
  - No minimal counterexample to $\chi'_s(G) \le 20$ ($\Delta \le 4$) exists with **$|V(G)| \le 17$** (covering both $4$-regular graphs and all eligible degree-$3$ graphs).
  - No minimal counterexample containing any degree-$3$ vertex exists with **$|V(G)| \le 18$**.
  - Unconditionally in Lean 4 (without computer enumeration): no minimal counterexample containing a triangle exists with **$|V(G)| \le 14$** (`minimal_counterexample_triangle_card_ge_15`).
- **Empirically tested (not exhaustive beyond $n = 17$ for $4$-regular / $n = 18$ for deg-$3$):**
  - 9,807,883 additional graphs up to $n = 48$ across structured, high-girth, evolutionary, and adversarial families; 55 top directed candidates + all 26 hard $n = 17$ candidates SAT-certified $20$-colorable (with all 4 hardest $n = 17$ classes certified $\chi'_s \le 13$).
- **Open status:** Erdős Problem #149 for $\Delta = 4$ remains **OPEN** ($|V(G)| \ge 18$ for any hypothetical minimal counterexample).
