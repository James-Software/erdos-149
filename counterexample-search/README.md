# Constrained Counterexample Search for Erdős Problem #149 ($\Delta = 4$)

This directory contains a self-contained, reproducible C++20 and Python research suite conducting a rigorous, formally-constrained counterexample search against **Erdős Problem #149** (the Erdős–Nešetřil Conjecture for maximum degree $\Delta = 4$: whether every finite simple graph with $\Delta(G) \le 4$ satisfies $\chi'_s(G) \le 20$).

Every mandatory structural restriction used in exhaustive search is derived strictly from the **45 formally verified Lean 4 theorems** in [`../ErdosProof/`](../ErdosProof/) — see [`CONSTRAINTS.md`](CONSTRAINTS.md) for the exact theorem-by-theorem mapping and [`RESULTS.md`](RESULTS.md) for complete certified findings and benchmarks.

---

## Directory Structure

```text
counterexample-search/
├── README.md                  # Architecture & reproducibility instructions (this file)
├── CONSTRAINTS.md             # Phase 1: Formal Lean 4 theorem -> computational constraint validation
├── RESULTS.md                 # Phases 2–5: Exact coverage tables, benchmarks, certified findings
├── Makefile                   # One-command build, test, benchmark, exhaustive, directed targets
├── config/
│   ├── exhaustive.json        # Exhaustive search parameters and verified scope
│   └── directed.json          # Directed search parameters and SAT escalation settings
├── include/
│   ├── graph.hpp              # Bitset SmallGraph (n<=32), general Graph, L(G)^2, exact verifier
│   ├── constraints.hpp        # Incremental monotone constraints, exact deg-3 check, exact ess-5-EC max-flow
│   ├── canonical.hpp          # McKay individualization-refinement canonical labeling (isomorphism-free)
│   ├── coloring.hpp           # Fast DSATUR, TabuCol, exact max clique, max induced matching, exact B&B
│   └── sat_drat.hpp           # DIMACS CNF encoder for L(G)^2 coloring + proof-producing CDCL (DRAT)
├── src/
│   ├── exhaustive_search.cpp  # Phase 2: Parallel, checkpointed isomorphism-free constrained generator
│   ├── directed_search.cpp    # Phase 3: SA + GA + structured families + adversarial alpha_ind minimizer
│   ├── sat_certify.cpp        # Phase 4: Exact SAT certification CLI + DRAT emitter + 21-coloring verifier
│   ├── drat_verify.cpp        # Phase 4: Standalone independent C++20 DRAT UNSAT proof verifier
│   ├── benchmark_compare.cpp  # Phase 5: Single-threaded head-to-head benchmark vs original search
│   └── test_suite.cpp         # Comprehensive unit & mathematical soundness test suite
├── scripts/
│   ├── validate_constraints.py # Independent Python cross-validation of all Phase 1 equivalences
│   └── verify_drat.py          # Independent Python DRAT proof & strong coloring verifier
├── checkpoints/               # Resumable per-work-unit search checkpoints
├── results/                   # Saved benchmark logs, directed summaries, SAT certification outputs
└── lean_cert/                 # Lean 4 certification protocol (triggered if UNSAT ever found)
```

---

## Quick Start & Reproducibility

Requires only a C++20 compiler (`clang++` or `g++`) and Python 3.8+ (standard library only; zero external dependencies).

```bash
cd counterexample-search

# 1. Build all binaries and run the full soundness, zero-loss, and DRAT verification test suite
make test

# 2. Run the Phase 5 head-to-head benchmark (constrained vs. original search/exhaustive_n11.cpp)
make benchmark

# 3. Reproduce Phase 2 exhaustive search (resumable via checkpoints/)
./bin/exhaustive_search --min-n 12 --max-n 16 --mode all --threads 14 --split-u 5 --checkpoint-dir checkpoints --no-track-pre
./bin/exhaustive_search --min-n 17 --max-n 18 --mode deg3 --threads 14 --split-u 6 --checkpoint-dir checkpoints --no-track-pre

# 4. Reproduce Phase 3 directed counterexample search + Phase 4 exact SAT certification
./bin/directed_search --threads 14 --scale 12.0 \
  --out-candidates results/directed_hard_candidates.txt \
  --out-report results/directed_summary.txt
./bin/sat_certify --input results/directed_hard_candidates.txt --k 20 --timeout 60 --out-dir results/sat_certs
```

---

## Key Highlights

- **Exact Search-Space Reduction:** Using formally verified diamond-free, $K_{2,3}$-free, degree-$3$ extension, and essential $5$-edge-connectivity theorems eliminates **94.48%** of all $8{,}943{,}749$ connected $4$-regular isomorphism classes on $5 \le n \le 16$ (verified zero-loss against OEIS A006820 on $5 \le n \le 12$), yielding an **`18,310×`** single-threaded speedup at $n = 11$ over the previous unconstrained search (`search/exhaustive_n11.cpp`).
- **New Exhaustive Frontier ($|V(G)| \ge 17$):** Exhaustively verifies strong $20$-edge-colorability across all **1,484,336 unique eligible isomorphism classes** ($59{,}048{,}177$ raw instances), eliminating all minimal counterexamples on **$n \le 16$** (both $4$-regular and degree-$3$) and all minimal degree-$3$ counterexamples on **$n \le 18$**.
- **Directed Search & Exact SAT Certification:** Evaluates **9,807,883** graphs ($2{,}913{,}679$ inside the constrained manifold) across SA, GA, structured families, and $\alpha_{\text{ind}}$-minimization; all 55 top candidates are SAT-certified $20$-colorable by our exact proof-producing CDCL solver with DRAT verification tested end-to-end in both C++20 and Python.
- **No Counterexample Discovered:** Erdős Problem #149 for $\Delta = 4$ remains **open**.
