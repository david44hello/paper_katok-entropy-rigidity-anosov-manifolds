# Katok's Entropy Rigidity Conjecture Holds for All Closed Anosov Manifolds Without Curvature Assumptions

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v1` (December 17, 2026)

This repository contains the frozen manuscript (`v1`), public LaTeX source with figures, and Lean 4 formalization companion (`lean/` and `comparator/`) for *Katok's Entropy Rigidity Conjecture Holds for All Closed Anosov Manifolds Without Curvature Assumptions*.

## Summary

Let `(M, F)` be a closed connected smooth strongly convex reversible Finsler manifold of dimension `n ≥ 3` with Anosov unit-speed geodesic flow `φ_t`, with no assumption on the sign of flag or sectional curvature. Extending OpenAI (2026) both to arbitrary curvature sign and to reversible Finsler geometry, we prove that the normalized Liouville measure `m_L` maximizes topological entropy, `h_{m_L}(φ_1) = h_top(φ_1)`, if and only if `(S_F^* M, α, φ_t)` is strictly contact `C^∞`-conjugate (time-preservingly, without passing to a finite cover) to the geodesic flow of a closed negatively curved rank-one locally symmetric Riemannian manifold. For Riemannian metrics this proves Katok's 1982 entropy rigidity conjecture for all closed Anosov manifolds of dimension `n ≥ 3` (`∇_g R_g = 0`, complementing Katok's surface theorem) and finite-manifold-cover orbifolds. For reversible Finsler metrics we construct infinite-dimensional non-Riemannian families with prescribed Cartan tensor and `Vol_HT < Vol_BH`, and establish `h_vol(F) = h_top(φ_1)` alongside a seven-way thermodynamic and periodic-orbit fluctuation rigidity equivalence.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/katok_entropy_rigidity_anosov_manifolds_v1.pdf` | Frozen `v1` manuscript PDF (27 pages) |
| `paper/katok_entropy_rigidity_anosov_manifolds.tex` | Public LaTeX source for `v1` |
| `paper/figs/` | Three vector figure PDFs |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`AnosovRigidity`, `13` unconditional `PROVED` declarations across `12` `.lean` files, `0` custom axioms, `0` cited results) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, figures, repository metadata, and frozen statement digest |

## Lean 4 Verification Scope

- **Scope (`13` unconditional `PROVED` declarations, `0` custom axioms, `0` cited results; Theorems 1.1, 1.2, 1.3, 1.5, and Corollary 1.4 kept in paper):** Selected matrix and moment inequalities of Section 7 are verified in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) and checked with `lake comparator` using `nanoda 0.4.32`, including (7.9) and, for `ℍ_ℝ^n`, `ℍ_ℂ^m`, and `ℍ_ℍ^m`, the pointwise bound in (7.8) with its equality case, together with the step from the central limit theorem to (1.10) in Section 8 and the explicit computations of Section 6. Theorems 1.1, 1.2, 1.3, and 1.5 and Corollary 1.4 remain outside the formalization. See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem mappings.

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && bash scripts/check.sh)
```

For the sandboxed comparator check, see [`comparator/README.md`](comparator/README.md).

## License

- Manuscript and figures (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).
