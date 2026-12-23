# Katok's Entropy Rigidity Conjecture Holds for All Closed Anosov Manifolds Without Curvature Assumptions

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** Version 2 (December 22, 2026)

This repository contains the paper (Version 2), its LaTeX source with figures, and the Lean 4 files in `lean/` and `comparator/`.

## Abstract

In 1982 Katok conjectured that a closed negatively curved manifold is locally symmetric if its Liouville measure has maximal entropy. OpenAI (2026) proved this in every dimension at least three. Building on that proof, we show that negative curvature can be replaced by the Anosov property of the geodesic flow. For a closed Riemannian manifold of dimension at least three with Anosov geodesic flow, the Liouville entropy equals the topological entropy if and only if the metric is locally symmetric of negative curvature. For reversible Finsler metrics in the same setting, equality holds if and only if the geodesic flow is smoothly conjugate, as a contact flow, to that of such a locally symmetric manifold. The Finsler metric itself need not be Riemannian: following Abbondandolo, Alves, Sağlam, and Schlenk, we give explicit infinite-dimensional families of examples. In this setting, the topological entropy of every reversible Finsler metric is the growth rate of volume in the universal cover.

## Repository contents

| Path | Description |
| --- | --- |
| `paper/katok_entropy_rigidity_anosov_manifolds_v2.pdf` | The paper, Version 2 (35 pages) |
| `paper/katok_entropy_rigidity_anosov_manifolds.tex` | LaTeX source |
| `paper/figs/` | Four figures (PDF) |
| `lean/` | Lean 4 files, unchanged since Version 1 |
| `comparator/` | Files for the check with `lake comparator`, unchanged since Version 1 |
| `SHA256SUMS` | Checksums |

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_katok-entropy-rigidity-anosov-manifolds/tree/v1/lean (checked with `lake comparator` using `nanoda` 0.4.32). The 13 checked statements are supporting steps only. For the barycenter construction of Appendix C, they are inequality (C.9); for `ℍ_ℝ^n`, `ℍ_ℂ^m`, and `ℍ_ℍ^m`, the bound (C.8) at one point with its equality case, given (C.7), the formula for `K`, and that `A` and `H` are positive definite; and, in this equality case, the almost-everywhere identity used for (1.8). For (1.10), it is the step from the limit law to small intervals, without the rescaling by `√T`. For Section 6, they are the values of `Λ`, the derivative in (6.4), and an explicit solution of the scalar equation before (6.6) with the third derivative computed from it. All proofs use only Lean's three standard axioms. Theorems 1.1, 1.2, 1.3, and 1.5 and Corollary 1.4 are not formalized in Lean.

The Lean files cite the numbers and source lines of Version 1. The barycenter proof in Section 7 of Version 1 is Appendix C of Version 2, and its equations (7.1) to (7.9) are now (C.1) to (C.9). The numbers (1.8), (1.10), (6.3), (6.4), and (6.6) are the same in both versions. "Section 8, Part 3" in the Lean files is the paragraph "Small intervals" in Section 8 of Version 2.

## How to verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && bash scripts/check.sh)
```

For the check with `lake comparator`, see [`comparator/README.md`](comparator/README.md).

## License

- Paper and figures (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 files, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (26 files: PDF, TeX source, source archive, supplemental files) | RFC 3161 (DigiCert): `2026-12-22 22:16:59 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981239** (`2026-12-22 22:53:33 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
