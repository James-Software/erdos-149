# Lean 4 Counterexample Certification Protocol

If Phase 2 or Phase 3 discovers a graph $G$ with $\Delta(G) \le 4$ whose $20$-colorability SAT encoding is certified **UNSAT** with a machine-checked DRAT proof, this directory provides the formal Lean 4 certification workflow (`CounterexampleCert.lean.template`).

## Certification Steps (Triggered Only on Genuine UNSAT)

1. **Preserve the graph** (`counterexample.graph`) and independently validate simplicity and $\Delta(G) \le 4$.
2. **Generate & verify DRAT UNSAT certificate** for $20$-colorability of $L(G)^2$ using both `drat_verify` (C++20) and `scripts/verify_drat.py` (Python).
3. **Produce & verify an explicit $21$-coloring** (`counterexample_k21.coloring`) directly edge-by-edge on $G$.
4. **Minimize the counterexample** (iteratively test vertex/edge deletions via exact SAT until minimal).
5. **Formalize in Lean 4** inside `ErdosProof/`:
   - Define `G : LooplessMultigraph (Fin n) (Fin m)` from the verified edge list.
   - Prove `G.IsSimple` and `G.MaxDegreeLe 4` by `decide`.
   - Prove `G.HasStrongColoring 21` by exhibiting the explicit coloring map `Fin m → Fin 21` and verifying `IsStrongColoring` by `decide`.
   - Certify `¬ G.HasStrongColoring 20` either via verified LRAT/DRAT proof reflection in Lean 4 (`bv_decide` / verified RUP checker over `L(G)^2`'s CNF) or finite branch-and-bound reflection.

*Current status:* **No counterexample has been discovered.** All exhaustively enumerated graphs ($n \le 16$ all degree sequences; $n \le 18$ eligible degree-$3$ graphs) and all directed search candidates were rigorously verified to admit valid strong $20$-edge-colorings.
