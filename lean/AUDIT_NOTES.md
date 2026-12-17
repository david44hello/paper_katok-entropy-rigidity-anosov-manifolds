# Audit notes

Notes for readers of [AUDIT.md](AUDIT.md) and [CLAIM_MAP.tsv](CLAIM_MAP.tsv). The map's line numbers refer to the paper's TeX source of version 1.02.

## Status words

- `UNCONDITIONAL`: proved in Lean from the three standard axioms alone, with only the hypotheses stated in the theorem.
- `NOT-FORMALIZED`: outside the formalization, for the reason given in the map.
- `NOT-COUNTED`: text with no new mathematical claim (the traceability table of Appendix A).

## Rows that need a remark

- `eq_7_9_eigenvalues` and `eq_7_9` state (7.9) twice: in the eigenvalue form that the text proves, and in the printed matrix form.
- `eq_7_8` takes (7.7), `K DPₓ = h₀ C`, and the Case 2 form of `K` as hypotheses. The text derives them from the barycenter equation and from the stable Jacobi equation of the symmetric space; those derivations are not formalized. Case 1, the Cayley plane, rests on Ruan's theorem and is not included.
- `sec7_exact_marking` gives the zero mean square and the almost-everywhere identity `b = DPₓ a`. The marking (1.8) itself, which also needs the endpoints of geodesics, is not formalized.
- `sec8_small_interval` is a general statement about probability measures on `ℝ`. The text applies it to the law of `T^{−1/2}(A(γ) − c_ψ ℓ(γ))`, with radius `T^{−1/2}(r(T) + |c_ψ| Δ)`, to obtain (1.10) from the central limit theorem. The central limit theorem itself is not formalized.
- `eq_6_4` and `sec6_third_deriv` check computations. That their results are the components of the Cartan tensor named in (6.4) and (6.6) rests on (6.3) and on Legendre duality, which are not formalized. `sec6_third_deriv` is the local scalar model near `t = 0`.
- `sec6_witness_quadratic` holds for every real matrix `(aᵢⱼ)`, not only symmetric ones.

## Route differences

See [WHAT_TO_READ.md](WHAT_TO_READ.md), section "Where Lean takes another route".

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
