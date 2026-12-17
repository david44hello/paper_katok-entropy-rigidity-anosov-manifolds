# Lean proofs: the matrix, moment and calculus steps of an entropy rigidity argument

After posting, the paper's link will be on the [front page of this repository](https://github.com/david44hello/paper_katok-entropy-rigidity-anosov-manifolds).

This folder proves in Lean 4 the self-contained steps of the paper that Lean's mathematical library (Mathlib) can express. From Section 7, the barycenter proof of Theorem 1.3: inequality (7.9) with its equality case; the AM–GM, Cauchy–Schwarz and Case 2 determinant bounds of (7.8); at one point in Case 2, the bound `|Jac P(x)| ≤ 1` from (7.7), with what equality forces; and the almost-everywhere identity on the way to (1.8). From Section 8: the step from a central limit theorem to (1.10). From Section 6: the explicit computations behind (6.4) and (6.6). The paper's main results, Theorems 1.1, 1.2, 1.3 and 1.5 and Corollary 1.4, are not formalized: Mathlib has no theory of Anosov geodesic flows of Finsler or Riemannian manifolds and their entropy. No theorem here takes a cited result as given, and the Lean files contain no axioms of their own.

What is proved, and what is outside the formalization: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 13 distinct declarations across 13 mapped rows (13 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
