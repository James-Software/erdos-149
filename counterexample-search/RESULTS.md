# Counterexample Search Results (`RESULTS.md`)

**Hardware:** Apple Silicon (`arm64`), 15 CPU cores (14 worker threads used), 24 GB RAM, Apple Clang 21.0.0 (`-O3 -std=c++20 -pthread`).  
**Headline Verdict:** **No counterexample to Erdős Problem #149 ($\Delta = 4$) was discovered.**  
Every eligible minimal-counterexample candidate on $n \le 16$ vertices (all degree sequences, both $4$-regular and degree-$3$), every eligible degree-$3$ candidate on $n \in \{17, 18\}$, and all **9,807,883** directed-search graphs ($12 \le n \le 48$) were strongly $20$-colored and verified.

> **Scope & Honesty Notice:** Exhaustive finite verification eliminates all minimal counterexamples up to the stated vertex bounds ($n \le 16$ unconditionally; $n \le 18$ for graphs containing degree-$3$ vertices), raising the computationally verified lower bound on any counterexample from $|V(G)| \ge 12$ to **$|V(G)| \ge 17$**. Finite verification does **not** prove the Erdős–Nešetřil conjecture for all finite graphs; Erdős Problem #149 at $\Delta = 4$ remains **open**.

---

## 1. Phase 1 & 2: Exhaustive Constrained Isomorphism-Free Search

### 1.1 Zero-Loss Completeness Verification Against OEIS A006820 ($5 \le n \le 12$)

Our constrained 3-case monotone generator (`t_max ∈ {0, 1, 2}`, incremental diamond-free & $K_{2,3}$-free pruning, twin-class prefix symmetry breaking, exact essential $5$-edge-connectivity, and exact McKay individualization-refinement `Canonicalizer`) was cross-checked directly against unconstrained connected $4$-regular enumeration (`./bin/exhaustive_search --verify-zero-loss --max-n 12`):

| $n$ | Unconstrained Unique (OEIS A006820) | Unconstrained Filtered Eligible | Constrained Generator Eligible | Exact Match? | Reduction |
| --: | ----------------------------------: | ------------------------------: | -----------------------------: | :----------: | --------: |
| 5 | 1 | 0 | 0 | **YES** | 100.00% |
| 6 | 1 | 0 | 0 | **YES** | 100.00% |
| 7 | 2 | 0 | 0 | **YES** | 100.00% |
| 8 | 6 | 0 | 0 | **YES** | 100.00% |
| 9 | 16 | 1 | 1 | **YES** | 93.75% |
| 10 | 59 | 2 | 2 | **YES** | 96.61% |
| 11 | 265 | 2 | 2 | **YES** | 99.25% |
| 12 | 1,544 | 40 | 40 | **YES** | 97.41% |

### 1.2 Full Exhaustive Coverage ($5 \le n \le 16$ All Degree Sequences; $17 \le n \le 18$ Degree-$3$ Graphs)

Every unique eligible isomorphism class below was verified to admit a valid strong $20$-edge-coloring (checked edge-by-edge directly on $G$). Notice that for $n \le 13$, $n_3 = 0$ is **mathematically forced** by `deg_three_extension_20` ($|B_2(v_0)| = 13$ with $12$ degree-$4$ vertices, plus $n_3$ even).

| $n$ | $n_3$ | $\|E\|$ | OEIS A006820 ($n_3=0$) | Raw Monotone Leaves | Passed Ess. 5-EC (Raw) | **Unique Eligible Iso Classes** | Max DSATUR | DSATUR $> 20$ | SAT Escalated | Non-$20$-Colorable | Wall Time (14T) |
| --: | ----: | ------: | ---------------------: | ------------------: | ---------------------: | ------------------------------: | :--------: | ------------: | ------------: | -----------------: | --------------: |
| 5–8 | 0 | 10–16 | 10 | 0 | 0 | **0** | — | 0 | 0 | **0** | 0.00s |
| 9 | 0 | 18 | 16 | 1 | 1 | **1** | 11 | 0 | 0 | **0** | 0.00s |
| 10 | 0 | 20 | 59 | 5 | 5 | **2** | 12 | 0 | 0 | **0** | 0.00s |
| 11 | 0 | 22 | 265 | 8 | 8 | **2** | 13 | 0 | 0 | **0** | 0.00s |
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

- **Mathematically certified (Lean 4 + exhaustive exact computation):**
  - No minimal counterexample to $\chi'_s(G) \le 20$ ($\Delta \le 4$) exists with **$|V(G)| \le 16$** (covering both $4$-regular graphs and all eligible degree-$3$ graphs).
  - No minimal counterexample containing any degree-$3$ vertex exists with **$|V(G)| \le 18$**.
- **Empirically tested (not exhaustive beyond $n = 16$ for $4$-regular / $n = 18$ for deg-$3$):**
  - 9,807,883 additional graphs up to $n = 48$ across structured, high-girth, evolutionary, and adversarial families; 55 top candidates SAT-certified $20$-colorable.
- **Open status:** Erdős Problem #149 for $\Delta = 4$ remains **OPEN** ($|V(G)| \ge 17$ for any hypothetical minimal counterexample).
