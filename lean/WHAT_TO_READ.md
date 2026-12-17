# What to read

This folder proves in Lean 4 the self-contained matrix, moment and calculus steps of the paper. The paper's main results are not formalized.

From Section 7, the barycenter proof of Theorem 1.3, it proves: inequality (7.9) with its equality case; the AM–GM and Cauchy–Schwarz bounds and the Case 2 bound on `det K` used in (7.8); the arithmetic `d/h₀ ≤ 1/2`; at one point in Case 2, the implication from (7.7) to `|Jac P(x)| ≤ 1` and to what equality forces; and the almost-everywhere identity `b = DPₓ a`, a step toward (1.8). From Section 8, it proves the step from a central limit theorem to (1.10). From Section 6, it proves the explicit computations: the functional `Λ`, the constant in (6.4) and the local scalar model before (6.6).

The paper's main results, Theorems 1.1, 1.2, 1.3 and 1.5 and Corollary 1.4, are not formalized. They concern Anosov geodesic flows of Finsler and Riemannian manifolds, their Liouville and Bowen–Margulis measures, the measure entropy and pressure of flows, and rank-one locally symmetric spaces. Lean's mathematical library (Mathlib) has general topological entropy, flows and some Riemannian geometry, but not this theory.

The paper's claims are listed in [CLAIM_MAP.tsv](CLAIM_MAP.tsv): the Lean theorem for each formalized claim, or the reason a claim is outside the formalization. The statements are in [AnosovRigidity/Paper/Statements.lean](AnosovRigidity/Paper/Statements.lean), and the shared definitions are in [AnosovRigidity/Defs.lean](AnosovRigidity/Defs.lean). [AUDIT.md](AUDIT.md) lists the axioms Lean reports for each theorem: only `propext`, `Classical.choice` and `Quot.sound`. The Lean files contain no axioms of their own, and no theorem takes a cited result as a hypothesis.

## The definitions

- Matrices are real `n × n` matrices indexed by `Fin n`. `PosDef` is Mathlib's positive definiteness, which includes symmetry. `orthogonalGroup` is the group of matrices `J` with `J Jᵀ = I`.
- `moment μ u v` is the matrix `𝔼[u vᵀ]`, whose `(i, j)` entry is `∫ uᵢ vⱼ dμ`. In Section 7, `A = 𝔼[a aᵀ]`, `H = 𝔼[b bᵀ]` and `C = 𝔼[b aᵀ]`, for the probability measure `σ̄ₓ` and the unit vectors `a = db_η(x)` and `b = dB_ξ(P(x))`.
- `e₁` and `e₂` are the first two coordinate vectors of `ℝⁿ` (`n = k + 2`). `sqNorm p = ∑ pᵢ²`, and `witnessΛ k u = u(e₁) + u(e₂) − u((e₁ + e₂)/√2) − u((e₁ − e₂)/√2)` is the functional `Λ` of Section 6. It only evaluates `u` at unit vectors.

## Proved

From Section 7:
- (7.9): for `n ≥ 3` and a positive definite `H` with `tr H = 1`, `det((I − H)/(n − 1)) ≥ n^{−n}(nⁿ det H)^{1/(n−1)}`, with equality if and only if `H = I/n`. It is also proved in the eigenvalue form that the text proves.
- The AM–GM step of (7.8): for `n ≥ 3` and a positive definite `A` with `tr A = 1`, `det A ≤ n^{−n}`, with equality if and only if `A = I/n`.
- The Cauchy–Schwarz step of (7.8): `|det C| ≤ √(det H · det A)`, for every probability measure and measurable unit vectors `a`, `b`.
- Case 2 (`ℍ_ℝⁿ`, `ℍ_ℂᵐ`, `ℍ_ℍᵐ`): with `h₀ = n + d − 2`, a positive definite `H` with `tr H = 1`, and `K = I − H + ∑ Jᵢ H Jᵢᵀ` for any orthogonal `J₁, …, J_{d−1}`, `det K ≥ (h₀/√n)ⁿ √(det H)`. Equality holds if and only if `H = I/n`, and then `K = (h₀/n) I`. The concavity of `log det` that the text uses is proved, not assumed.
- `d/h₀ ≤ 1/2` for every non-Cayley rank-one space of dimension `n ≥ 3`: the three printed inequalities.
- (7.7)–(7.8) at one point in Case 2: if `A` and `H` are positive definite, `K` has the Case 2 form, and `K DPₓ = h₀ C` (7.7), then `|det DPₓ| ≤ 1`. If `|det DPₓ| = 1`, then `A = H = I/n`, `K = (h₀/n) I`, and `DPₓ = n C` is orthogonal. The form of `K`, which the text derives from the stable Jacobi equation, and (7.7), which it derives by differentiating the barycenter equation, are hypotheses of this theorem.
- Toward (1.8): if `A = H = I/n` and `DPₓ = n C` is orthogonal, then `𝔼‖b − DPₓ a‖² = 0`, so `b = DPₓ a` almost everywhere.

From Section 8:
- Toward (1.10): if probability measures `ρᵢ` on `ℝ` converge weakly to a probability measure without atoms (such as `𝒩(0, σ²)` with `σ > 0`), and radii `rᵢ` tend to `0`, then `sup_x ρᵢ([x − rᵢ, x + rᵢ]) → 0`. The text applies this to the law of `T^{−1/2}(A(γ) − c_ψ ℓ(γ))` with radius `T^{−1/2}(r(T) + |c_ψ| Δ)`.

From Section 6:
- `Λ(Q) = 0` for every quadratic form `Q(p) = ∑ aᵢⱼ pᵢ pⱼ` (for every real matrix `(aᵢⱼ)`), and `Λ(2p₁⁴/|p|²) = 1`.
- (6.4): `t⁴/(t² + 4) = t² − 4 + 16/(t² + 4)`, and `−(s/2) · d³/dt³[t⁴/(t² + 4)]` at `t = 1` is `−(576/625) s`.
- Before (6.6): `y(s, t) = t/√(1 − 2βst²)` solves `∂_s y = β y³` wherever `1 − 2βst² > 0`, and `½((1 + y(s, t))² + 1)` has third `t`-derivative `6sβ` at `t = 0`.

## Not formalized

Theorems 1.1, 1.2, 1.3 and 1.5, Corollary 1.4 and Remark 1.6; Sections 2–5; in Section 6, the deformation `Φ_s`, Legendre duality (the step from the computations to the Cartan tensor in (6.4) and (6.6)) and the Blaschke–Santaló paragraph; in Section 7, the barycenter construction, (7.1)–(7.7), Case 1 (the Cayley plane, which rests on Ruan's theorem), the integration of (7.8) over `M` and the converse; and Section 8, apart from the step above, including the central limit theorem itself. The reasons are in [CLAIM_MAP.tsv](CLAIM_MAP.tsv).

## Where Lean takes another route

- (7.9): the text moves mass between the largest and the smallest eigenvalue on a truncated simplex. The Lean proof shows that a minimizer of `F(λ) = ∑ ((n − 1) log(1 − λᵢ) − log λᵢ)` exists on a compact truncated simplex, and that the same mass-moving step rules out every point other than `λᵢ = 1/n`. The matrix form follows from the spectral theorem.
- Case 2: the text applies concavity of `log det` to a convex combination. The Lean proof uses the supporting-plane inequality `log det X ≤ log det M + tr(M⁻¹ X) − n` at `M = K/h₀`.
- The Cauchy–Schwarz step: the text bounds `H^{−1/2} C A^{−1/2}` as a contraction. The Lean proof shows that the block matrix `𝔼[(b; a)(b; a)ᵀ]` is positive semidefinite and uses its Schur complement.
- Section 8: the text uses that convergence in distribution to a continuous limit is uniform on `ℝ`. The Lean proof applies the Portmanteau theorem to fixed closed neighborhoods of finitely many centers, chosen by compactness, and bounds the mass outside a large ball by one closed tail set.

## Comparing the statements

The folder [comparator](../comparator) holds `Challenge.lean`, which states the theorems of `AnosovRigidity/Paper/Statements.lean` with their proofs left open, and `comparator.json`, which lists them and permits only the axioms `propext`, `Classical.choice` and `Quot.sound`. `lake comparator` checks that each listed theorem is proved in the library with exactly the challenge's statement and only those axioms. It does not check that the statements match the paper. [comparator/README.md](../comparator/README.md) gives the commands.

## How this release was checked

All checks below ran on the same Lean files, with Lean 4.35.0 and Mathlib for Lean 4.35.0.

- `bash scripts/check.sh` from an empty build of the project: exit 0, with the three lines given in [README.md](README.md).
- `#print axioms` for each of the 13 theorems: only `propext`, `Classical.choice` and `Quot.sound`, as in [AUDIT.md](AUDIT.md); [PrintAxioms.lean](PrintAxioms.lean) repeats them.
- The Lean kernel replayed the 9 modules containing declarations. The root module contains imports only.
- The export of the 13 theorems with all their dependencies was checked by Lean's kernel checkers `leanchecker` and `leanchecker-paranoid` (export mode), by Lean4Lean (import mode), by con-leche and con-ron (verified mode), and by NanoDa, both the version bundled with the comparator and NanoDa 0.4.32 (two runs of one checker). All seven checker runs passed.
- `lake comparator` in standard mode and in `--paranoid` mode, each with the NanoDa bundled with the comparator and with NanoDa 0.4.32: all four runs accepted the 13 statements, ending with `Your solution is okay!`. The first run exported both sides in the sandbox; the other three used the same exports, checked by SHA-256. The `--paranoid` mode also runs the bundled NanoDa among its kernels.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
