# AI Assistance and Methodology Disclosure

## Transparency Statement

This repository and the accompanying unreviewed research note (`note/strong_edge_coloring_gluing.pdf`) are the product of an **AI-assisted mathematical research workflow**.

Substantial contributions were made by **Google Gemini** and associated agentic formal-verification and software-engineering systems across all phases of the project, including:

1. **Mathematical Exploration & Proof Discovery:** Formulating the Frobenius–König / Hall permutation-gluing approach for strong edge-colorings, identifying the exact extremal characterization at $k = \Delta t + \Delta - 2$, discovering the multigraph counterexample showing why simplicity is required for the non-induced-matching corollary, identifying and closing outer-vertex overlap edge cases in the $K_{2,4}$ reduction, and constructing local freezing obstructions at $k = 20$.
2. **Formal Verification in Lean 4:** Translating mathematical definitions and proofs into Lean 4 + Mathlib, debugging tactic proofs, and verifying axiom dependencies across all 45 top-level theorems in `ErdosProof/`.
3. **Computational Experiments:** Writing C++20 exhaustive search and Python constructive-verification scripts in `search/` and `proof/`.
4. **Literature Review & Exposition:** Conducting targeted literature searches, drafting audit reports, and typesetting the LaTeX research note.

## Epistemic Status & Verification Guarantees

- **What IS mechanically guaranteed:** Every theorem declared in `ErdosProof/ErdosProof/*.lean` has been typechecked from source by the Lean 4 kernel (`leanprover/lean4:v4.37.0-rc1`) with zero `sorry`, zero `admit`, zero custom axioms, and zero `native_decide`/`unsafe` escapes. Axiom verification is reproducible via `ErdosProof/scripts/audit_axioms.lean` and enforced by GitHub Actions CI.
- **What is NOT resolved:** **Erdős Problem #149 (the Erdős–Nešetřil Conjecture) remains OPEN.** This project does not claim a proof of $\chi'_s(G) \le 20$ for $\Delta(G) \le 4$.
- **Unreviewed Status:** The research note and novelty/literature assessments have **not** yet undergone human peer review. In particular, while targeted searches found no prior published statement of $k \ge \Delta t + \Delta - 1$ or $k \ge \Delta t + \Delta - 2$ for strong edge-coloring cut-gluing, older, paywalled, or differently phrased literature cannot be ruled out without expert human review. The underlying Hall / Frobenius–König matching argument is explicitly acknowledged as classical mathematics.
- **Responsibility:** Human oversight directed the research goals, audited the definitions and scope claims, and bears ultimate responsibility for the repository and any remaining errors in informal prose or attribution.
