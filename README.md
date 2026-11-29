# Strong Edge-Coloring Cut-Gluing Bounds & Formally Verified Reductions (Erdős Problem #149)

[![Formal & Computational Verification CI](https://github.com/James-Software/erdos-149/actions/workflows/lean_ci.yml/badge.svg)](https://github.com/James-Software/erdos-149/actions/workflows/lean_ci.yml)

This repository contains an **unreviewed** mathematical research note, a complete **Lean 4 + Mathlib** formal verification (**`62`** top-level theorems across **8** modules, 14,683 lines, zero `sorry`, standard axioms only), independent audit documentation, and reproducible computational experiments (cross-checked against `nauty`) investigating **Erdős Problem #149** (the Erdős–Nešetřil Conjecture for strong edge-coloring, particularly at $\Delta(G) \le 4$).

> **Important Status Notice**
> - **Erdős Problem #149 remains OPEN.** This repository does **not** claim to prove $\chi'_s(G) \le 20$ for graphs with $\Delta(G) \le 4$.
> - **Unreviewed working note:** The companion manuscript [`note/strong_edge_coloring_gluing.pdf`](note/strong_edge_coloring_gluing.pdf) has not undergone peer review.
> - **AI assistance disclosure:** Google Gemini and automated formal-verification/coding tools played a substantial role in proposing proof strategies, discovering edge cases, authoring and debugging Lean 4 proofs, running computational checks, and drafting text. See [`AI_DISCLOSURE.md`](AI_DISCLOSURE.md) for full details.

---

## Summary of Main Results

All results below are formally proved in Lean 4 (`ErdosProof/`) and presented with self-contained proofs in [`note/strong_edge_coloring_gluing.pdf`](note/strong_edge_coloring_gluing.pdf):

1. **General Edge-Cut Gluing Bound ($k \ge \Delta t + \Delta - 1$):**
   For any finite loopless multigraph $G$ with $\Delta(G) \le \Delta$ and any edge-cut $E(S, S^c)$ of size $t$, if $k \ge \Delta t + \Delta - 1$ and both cut-contractions $G/S^c$ and $G/S$ admit strong $k$-edge-colorings, then $G$ admits a strong $k$-edge-coloring (`gluing_strong_coloring_general`).
   - *Underlying mechanism:* Classical Hall / Frobenius–König bipartite matching theorem (`hall_gluing_perm`), explicitly acknowledged as classical mathematics.
   - *Comparison with Huang, Santana, and Yu (2018):* Improves their essential $4$-edge-connectivity ($t \le 3$) at $k = 21$ to gluing across $3$-cuts at $k \ge 15$ and across $4$-cuts at $k \ge 19$ (essential $5$-edge-connectivity at $k \ge 19$).
2. **Extremal Refinement ($k \ge \Delta t + \Delta - 2$):**
   Via an exact extremal characterization of the combinatorial matching lemma at $M = d(t+1)-1$ (`hall_gluing_perm_or_extremal`), gluing at $k = \Delta t + \Delta - 2$ can fail *only* when every cut endpoint has degree $\Delta$, the cut is a matching, at least one side lacks bilateral common neighbors, and (for simple graphs with $\Delta \ge 3$) the cut is an **induced matching** (`gluing_strong_coloring_extremal`, `gluing_strong_coloring_non_induced_matching`).
   - *$\Delta = 4$ specialization:* Non-induced-matching $4$-cuts glue already at **$k \ge 18$** (`gluing_strong_coloring_18_non_induced_matching`).
   - *$\Delta = 3$ specialization:* Non-induced-matching $3$-cuts in simple subcubic graphs glue at **$k \ge 10$** (`gluing_strong_coloring_cubic_10`), hitting the exact Erdős–Nešetřil threshold for cubic graphs.
   - *Subtlety discovered in Lean 4:* Simplicity is genuinely necessary for the non-induced-matching corollary (multigraphs admit $(\Delta-1)$-fold parallel-edge obstructions).
3. **Pure Simple-Graph Essential $5$-Edge-Connectivity & Subgraph Density ($\Delta \le 4, k \ge 19$):**
   Combining `gluing_strong_coloring_19` with a general parallel-edge reduction at $k \ge 2\Delta^2 - 4\Delta + 2$ (`exists_simple_noncolorable_subgraph_general`) eliminates the multigraph-contraction caveat at $\Delta = 4$: even a minimal **simple-graph** counterexample to $\chi'_s \le k$ ($k \ge 19$) is essentially $5$-edge-connected (`minimal_simple_counterexample_no_nontrivial_4cut_19`) and satisfies $|E(G[S])| \le 2|S| - 3$ for every $2 \le |S| \le |V|-2$ (`subgraph_density_of_cut_ge_five`).
4. **Three-Way Sharpness Distinction:**
   - *Combinatorial sharpness (proved):* `hall_gluing_perm_sharp`, `sharpness_k18`.
   - *Methodological sharpness (proved):* Explicit simple-graph family $G_{\Delta,t}$ where fixed-coloring permutation gluing fails at $k = \Delta t + \Delta - 2$ (`methodological_sharpness`).
   - *Graph-theoretic sharpness (open):* Whether the threshold is tight when recoloring the contractions is permitted remains open.
5. **Unconditional Structural Reductions for $\Delta \le 4$ (No $4$-Regularity or Triangle-Freeness Assumed):**
   - $k \ge 17$: $\delta(G) \ge 3$ (`minimal_counterexample_min_deg_three`).
   - $k \ge 18$: $G$ is simple (`minimal_counterexample_simple_18`).
   - $k \ge 19$: No $K_4^-$ (diamond) or $K_4$ (`diamond_reduction_19`, `k4_reduction_19`, `minimal_counterexample_no_diamond_19`, `minimal_counterexample_no_k4_19`).
   - $k = 20$ (dense subgraphs & deg-$3$): No adjacent or distance-$2$ degree-$3$ vertices; no degree-$3$ vertex in $C_3$ or $C_4$ or adjacent to a triangle (`minimal_counterexample_no_tri_at_deg3_neighbor_20`); no induced $K_{3,3}$, $K_{2,4}$, or $K_{2,3}$ (`k33_reduction_20`, `k24_reduction_20`, `k23_case1_reduction_20`, `k23_case2_reduction_20`, `minimal_counterexample_no_k23_20`).
   - $k = 20$ (short-cycle isolation around triangles — `ShortCycleReductions.lean`, `HouseDumbbellC3C4.lean`): No **bowtie** (`minimal_counterexample_no_bowtie_20`), no **house** (`minimal_counterexample_no_house_20`), no **dumbbell** (`minimal_counterexample_no_dumbbell_20`), and no **$C_3$–$C_4$ shared vertex** (`minimal_counterexample_no_c3_c4_vertex_20`).
6. **Local $L(G)^2$ Structural Bounds & Triangle Order Bound (`StructuralBounds.lean`):**
   - Any minimal counterexample at $k = 20$ containing a triangle satisfies **$|V(G)| \ge 15$** unconditionally (`minimal_counterexample_triangle_card_ge_15`).
   - Closed edge-neighborhood bounds: $|E(G[N_G[u] \cup N_G[v]])| \le 7$ on every triangle edge (`minimal_counterexample_closed_tri_edge_nbhd_le_seven`, tight) and $\le 10$ on every edge (`minimal_counterexample_closed_edge_nbhd_le_ten`, tight).
   - Conflict-degree bound: every triangle edge has $\deg_{L(G)^2}(e) \le 20$ (`triangle_edge_conflict_deg_le_twenty`).
   - Matching strong clique bound: any matching strong clique $K$ satisfies $|K| \le 7$ (`strong_clique_matching_le_seven`).
7. **Independently Audited Exhaustive Frontier (`counterexample-search/`):**
   - Cross-checked 100% of all $8{,}943{,}749$ connected $4$-regular graphs ($5 \le n \le 16$) against Brendan McKay's `nauty`.
   - Under the Lean-verified C1–C10 constraints, exhaustive exact verification eliminates all minimal counterexamples with **$|V(G)| \le 17$** (all degree sequences) and all degree-$3$ minimal counterexamples with **$|V(G)| \le 18$** (raising the certified lower bound to **$|V(G)| \ge 18$**; see [`counterexample-search/RESULTS.md`](counterexample-search/RESULTS.md)).

---

## Repository Structure

```text
.
├── README.md                  # Project overview & reproducibility instructions
├── AI_DISCLOSURE.md           # Transparent AI assistance & methodology disclosure
├── REFERENCES.bib             # Complete verified BibTeX bibliography
├── note/
│   ├── strong_edge_coloring_gluing.tex   # Publication-ready LaTeX research note
│   └── strong_edge_coloring_gluing.pdf   # Compiled PDF
├── ErdosProof/                # Lean 4 + Mathlib formal verification project
│   ├── lakefile.toml
│   ├── lean-toolchain         # leanprover/lean4:v4.37.0-rc1
│   ├── lake-manifest.json
│   ├── ErdosProof.lean
│   ├── ErdosProof/
│   │   ├── FourCutGluing.lean
│   │   ├── StructuralReductions.lean
│   │   ├── ImprovedGluing.lean
│   │   ├── DenseSubgraphs.lean
│   │   ├── K24K23.lean
│   │   ├── ShortCycleReductions.lean
│   │   ├── HouseDumbbellC3C4.lean
│   │   └── StructuralBounds.lean
│   └── scripts/
│       └── audit_axioms.lean  # Runs #print axioms on all 62 top-level theorems
├── counterexample-search/     # Constrained C++20 exhaustive (n <= 17 / deg-3 n <= 18) & SAT/DRAT suite
├── proof/                     # Constructive Python verification & obstruction checks
├── search/                    # C++20 exhaustive (n <= 11) & heuristic search tools
├── AUDIT.md                   # Independent verification & axiom audit report
├── THEOREMS.md                # Formal-to-informal theorem catalog & proof summaries
├── NOVELTY.md                 # Literature comparison & originality assessment
├── SIGNIFICANCE.md            # Mathematical significance & bottleneck analysis
├── REPORT.md                  # Historical research log & experimental results
└── .github/workflows/lean_ci.yml  # Automated CI for Lean 4, Python, and C++
```

---

## Reproducibility Instructions

### 1. Formal Verification (Lean 4)
Install [`elan`](https://github.com/leanprover/elan) (the Lean toolchain manager), then run:

```bash
cd ErdosProof
lake exe cache get                        # Download prebuilt Mathlib cache (optional, faster)
lake build                                # Build all 8 modules (0 errors, 0 sorry)
lake env lean scripts/audit_axioms.lean   # Verify #print axioms on all 62 theorems
```

All 62 top-level theorems depend exclusively on `[propext, Classical.choice, Quot.sound]`.

### 2. Compiling the Research Note (LaTeX)
With `tectonic` (recommended) or standard `pdflatex` + `bibtex`:

```bash
tectonic note/strong_edge_coloring_gluing.tex
# or:
cd note && pdflatex strong_edge_coloring_gluing.tex && bibtex strong_edge_coloring_gluing && pdflatex strong_edge_coloring_gluing.tex && pdflatex strong_edge_coloring_gluing.tex
```

### 3. Constructive Python Verification & Local Obstructions
Requires Python 3.8+ (standard library only):

```bash
python3 proof/verify_4cut.py
python3 proof/verify_gluing_conflicts.py
python3 proof/verify_all_reductions.py
python3 proof/check_obstructions_and_k23.py
```

### 4. Exhaustive Small-Order Check ($5 \le n \le 11$, C++20)
Verifies $\chi'_s(G) \le 20$ across all $1{,}040{,}468$ connected $4$-regular simple graphs on $5 \le n \le 11$ vertices (with vertex-$0$ neighborhood canonicalization, covering all $350$ isomorphism classes with zero deduplication loss; runtime $\approx 2.3\,\text{s}$):

```bash
c++ -O3 -std=c++20 -o /tmp/exhaustive_n11 search/exhaustive_n11.cpp
/tmp/exhaustive_n11
```

---

## Established Results vs. Open Problems

- **Established classical foundations:** Erdős–Nešetřil Conjecture (1985); Andersen (1992) & Horák–Qing–Trotter (1993) for $\Delta = 3$; Cranston (2006) ($\chi'_s \le 22$) and Huang–Santana–Yu (2018) ($\chi'_s \le 21$) for $\Delta = 4$; Hall (1935) / Frobenius (1917) / König (1931) matching theory.
- **Candidate original contributions in this repo (unreviewed):** General strong edge-coloring cut-gluing bound $k \ge \Delta t + \Delta - 1$; exact extremal refinement $k \ge \Delta t + \Delta - 2$ (including simplicity necessity and $\Delta = 3, k = 10$ / $\Delta = 4, k = 18$ specializations); pure simple-graph essential $5$-edge-connectivity at $k \ge 19$; formalized methodological sharpness construction $G_{\Delta,t}$; Lean 4 formalization of all 62 theorems including unconditional $K_4^-, K_4$ ($k \ge 19$), $K_{3,3}, K_{2,4}, K_{2,3}$ ($k = 20$), bowtie/house/dumbbell/$C_3$–$C_4$-vertex ($k = 20$), triangle order bound ($|V(G)| \ge 15$), and local $L(G)^2$ sparsity bounds; plus the `nauty`-audited certified lower bound $|V(G)| \ge 18$.
- **Unresolved problems:** Erdős Problem #149 for all $\Delta \ge 4$ (in particular $\chi'_s \le 20$ for $\Delta = 4$, blocked locally by isolated degree-$3$ and isolated short-cycle freezing obstructions); the conjectured $\omega(L(G)^2) \le 10$ bound for C1–C10 graphs; graph-theoretic sharpness $k^*(\Delta, t)$ of cut-gluing when recoloring is permitted; pure simple-graph cut-gluing for $\Delta \ge 5$ below $2\Delta^2 - 4\Delta + 2$.
