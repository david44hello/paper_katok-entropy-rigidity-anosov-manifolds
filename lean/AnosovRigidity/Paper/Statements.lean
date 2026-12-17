-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AnosovRigidity.Defs
public import AnosovRigidity.Proofs.SimplexDet
public import AnosovRigidity.Proofs.MatrixDet
public import AnosovRigidity.Proofs.CaseTwo
public import AnosovRigidity.Proofs.Computations
public import AnosovRigidity.Proofs.Moments
public import AnosovRigidity.Proofs.Intervals
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Statements of the paper

One theorem per formalized claim, named by the paper's numbering.

Theorems 1.1, 1.2, 1.3, 1.5 and Corollary 1.4 concern Anosov geodesic flows of Finsler and
Riemannian manifolds, their Liouville and Bowen–Margulis measures, measure entropy and pressure of
flows, and rank-one locally symmetric spaces. Lean's library has general topological entropy, flows
and some Riemannian geometry, but not the theory of Anosov geodesic flows and entropy rigidity
that these results need; they are not formalized (see the claim map).

Formalized here:
* Section 7, the pointwise matrix and moment steps of the barycenter argument: equation (7.9)
  with its equality case, the trace-one AM–GM bound and the Cauchy–Schwarz bound used in (7.8),
  the Case 2 bound on `det K`, the arithmetic `d/h₀ ≤ 1/2`, and, at one point in Case 2, the
  implication from (7.7) (a hypothesis) to `|Jac P(x)| ≤ 1` and to what equality forces, followed
  by the almost-everywhere identity `b = DPₓ a`, a step toward (1.8).
* Section 8: the step from a central limit theorem to (1.10), as a lemma on weak convergence to
  a limit without atoms.
* Section 6: the explicit computations (the functional `Λ`, the constant in (6.4), and the local
  scalar model before (6.6)).
-/

@[expose] public section

noncomputable section

namespace AnosovRigidity

open Matrix

/-! ## Section 7 -/

/-- Equation (7.9), in the eigenvalue form in which the text proves it: for
`n ≥ 3` and `λ₁, …, λₙ > 0` with `∑ λᵢ = 1`,
`∏ᵢ (1 − λᵢ)/(n − 1) ≥ n^{−n} (nⁿ ∏ᵢ λᵢ)^{1/(n−1)}`, with equality iff every `λᵢ = 1/n`. -/
theorem eq_7_9_eigenvalues {n : ℕ} (hn : 3 ≤ n) (lam : Fin n → ℝ)
    (hpos : ∀ i, 0 < lam i) (hsum : ∑ i, lam i = 1) :
    ((n : ℝ) ^ n)⁻¹ * ((n : ℝ) ^ n * ∏ i, lam i) ^ (1 / ((n : ℝ) - 1)) ≤
      ∏ i, ((1 - lam i) / ((n : ℝ) - 1)) ∧
    (((n : ℝ) ^ n)⁻¹ * ((n : ℝ) ^ n * ∏ i, lam i) ^ (1 / ((n : ℝ) - 1)) =
      ∏ i, ((1 - lam i) / ((n : ℝ) - 1)) ↔ ∀ i, lam i = 1 / (n : ℝ)) :=
  simplex_proved n hn lam hpos hsum

/-- Equation (7.9): for `n ≥ 3` and a symmetric positive definite
`n × n` matrix `H` with `tr H = 1`,
`det((I − H)/(n − 1)) ≥ n^{−n} (nⁿ det H)^{1/(n−1)}`, with equality iff `H = (1/n) I`. -/
theorem eq_7_9 {n : ℕ} (hn : 3 ≤ n) (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.PosDef)
    (htr : H.trace = 1) :
    ((n : ℝ) ^ n)⁻¹ * ((n : ℝ) ^ n * H.det) ^ (1 / ((n : ℝ) - 1)) ≤
      (((n : ℝ) - 1)⁻¹ • (1 - H)).det ∧
    (((n : ℝ) ^ n)⁻¹ * ((n : ℝ) ^ n * H.det) ^ (1 / ((n : ℝ) - 1)) =
      (((n : ℝ) - 1)⁻¹ • (1 - H)).det ↔
        H = (1 / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ)) :=
  simplex_det_proved n hn H hH htr

/-- Section 7, the AM–GM step used in (7.8): for `n ≥ 3`, a symmetric positive
definite matrix `A` with `tr A = 1` has `det A ≤ n^{−n}`, with equality iff `A = (1/n) I`. -/
theorem sec7_amgm_det {n : ℕ} (hn : 3 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef)
    (htr : A.trace = 1) :
    A.det ≤ ((n : ℝ) ^ n)⁻¹ ∧
      (A.det = ((n : ℝ) ^ n)⁻¹ ↔ A = (1 / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ)) :=
  amgm_det_proved n hn A hA htr

/-- Section 7: `d/h₀ ≤ 1/2` for every non-Cayley rank-one space of dimension
`n ≥ 3`: `1/(n − 1) ≤ 1/2` for `n ≥ 3` (`ℍ_ℝⁿ`), `2/(2m) ≤ 1/2` for `m ≥ 2` (`ℍ_ℂᵐ`), and
`4/(4m + 2) ≤ 2/5` for `m ≥ 2` (`ℍ_ℍᵐ`). -/
theorem sec7_d_div_h0 :
    (∀ n : ℕ, 3 ≤ n → (1 : ℝ) / ((n : ℝ) - 1) ≤ 1 / 2) ∧
    (∀ m : ℕ, 2 ≤ m → (2 : ℝ) / (2 * (m : ℝ)) ≤ 1 / 2) ∧
    (∀ m : ℕ, 2 ≤ m → (4 : ℝ) / (4 * (m : ℝ) + 2) ≤ 2 / 5) :=
  d_div_h0_proved

/-- Section 7, Case 2: for `ℍ_ℝⁿ` (`d = 1`, `n ≥ 3`), `ℍ_ℂᵐ` (`d = 2`,
`n = 2m`, `m ≥ 2`) and `ℍ_ℍᵐ` (`d = 4`, `n = 4m`, `m ≥ 2`), with `h₀ = n + d − 2`, a symmetric
positive definite `H` with `tr H = 1`, orthogonal `J₁, …, J_{d−1}`, and
`K = I − H + ∑ᵢ Jᵢ H Jᵢᵀ`: `det K ≥ (h₀/√n)ⁿ √(det H)`, with equality only at `H = (1/n) I`,
where `K = (h₀/n) I`. -/
theorem sec7_case2 {n d : ℕ}
    (hnd : (d = 1 ∧ 3 ≤ n) ∨ (d = 2 ∧ ∃ m : ℕ, 2 ≤ m ∧ n = 2 * m) ∨
      (d = 4 ∧ ∃ m : ℕ, 2 ≤ m ∧ n = 4 * m))
    (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.PosDef) (htr : H.trace = 1)
    (J : Fin (d - 1) → Matrix (Fin n) (Fin n) ℝ)
    (hJ : ∀ i, J i ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ) (hK : K = 1 - H + ∑ i, J i * H * (J i)ᵀ) :
    (((n : ℝ) + d - 2) / Real.sqrt n) ^ n * Real.sqrt H.det ≤ K.det ∧
    ((((n : ℝ) + d - 2) / Real.sqrt n) ^ n * Real.sqrt H.det = K.det ↔
      H = (1 / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ)) ∧
    (H = (1 / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) →
      K = (((n : ℝ) + d - 2) / n) • (1 : Matrix (Fin n) (Fin n) ℝ)) :=
  case2_proved hnd H hH htr J hJ K hK

/-- Section 7, the Cauchy–Schwarz step of (7.8): for a probability measure `μ` and measurable
unit vectors `a(ω), b(ω) ∈ ℝⁿ`, with `A = 𝔼[a aᵀ]`, `H = 𝔼[b bᵀ]` and `C = 𝔼[b aᵀ]`,
`|det C| ≤ √(det H · det A)`. -/
theorem eq_7_8_cauchy_schwarz {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] {n : ℕ} (a b : Ω → Fin n → ℝ)
    (ha : Measurable a) (hb : Measurable b)
    (ha1 : ∀ ω, ∑ i, a ω i ^ 2 = 1) (hb1 : ∀ ω, ∑ i, b ω i ^ 2 = 1) :
    |(moment μ b a).det| ≤ Real.sqrt ((moment μ b b).det * (moment μ a a).det) :=
  eq_7_8_cauchy_schwarz_proved μ a b ha hb ha1 hb1

/-- Section 7, (7.7)–(7.8) at one point `x` in Case 2, with the paragraph after (7.9) on
equality. The setting is that of Case 2 (`ℍ_ℝⁿ`, `ℍ_ℂᵐ`, `ℍ_ℍᵐ`, `h₀ = n + d − 2`): a probability
measure `μ` (the normalized `σ̄ₓ`), measurable unit vectors `a(ω), b(ω)`, positive definite
`A = 𝔼[a aᵀ]` and `H = 𝔼[b bᵀ]`, `C = 𝔼[b aᵀ]`, `K = I − H + ∑ᵢ Jᵢ H Jᵢᵀ` with orthogonal `Jᵢ`, and
the derivative `DPₓ` with `K DPₓ = h₀ C` (7.7). Then `|Jac P(x)| = |det DPₓ| ≤ 1` (7.8), and
equality forces `A = H = (1/n) I`, `K = (h₀/n) I` and `DPₓ = n C ∈ O(n)`. The form of `K`
(from the stable Jacobi equation) and (7.7) (from differentiating the barycenter equation) are
hypotheses here; their geometric derivations are not formalized. -/
theorem eq_7_8 {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] {n d : ℕ}
    (hnd : (d = 1 ∧ 3 ≤ n) ∨ (d = 2 ∧ ∃ m : ℕ, 2 ≤ m ∧ n = 2 * m) ∨
      (d = 4 ∧ ∃ m : ℕ, 2 ≤ m ∧ n = 4 * m))
    (a b : Ω → Fin n → ℝ) (ha : Measurable a) (hb : Measurable b)
    (ha1 : ∀ ω, ∑ i, a ω i ^ 2 = 1) (hb1 : ∀ ω, ∑ i, b ω i ^ 2 = 1)
    (hA : (moment μ a a).PosDef) (hH : (moment μ b b).PosDef)
    (J : Fin (d - 1) → Matrix (Fin n) (Fin n) ℝ)
    (hJ : ∀ i, J i ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ)
    (hK : K = 1 - moment μ b b + ∑ i, J i * moment μ b b * (J i)ᵀ)
    (DP : Matrix (Fin n) (Fin n) ℝ) (hKDP : K * DP = ((n : ℝ) + d - 2) • moment μ b a) :
    |DP.det| ≤ 1 ∧
    (|DP.det| = 1 →
      moment μ a a = (1 / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) ∧
      moment μ b b = (1 / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) ∧
      K = (((n : ℝ) + d - 2) / n) • (1 : Matrix (Fin n) (Fin n) ℝ) ∧
      DP = (n : ℝ) • moment μ b a ∧
      DP ∈ Matrix.orthogonalGroup (Fin n) ℝ) :=
  eq_7_8_proved μ hnd a b ha hb ha1 hb1 hA hH J hJ K hK DP hKDP

/-- Section 7, a step toward (1.8): when `A = H = (1/n) I` and `DPₓ = n C` is orthogonal, the
mean square `𝔼[‖b − DPₓ a‖²]` is `0` (the text computes it as
`tr H − 2 tr(DPₓᵀ C) + tr(DPₓᵀ DPₓ A) = 0`), so `b = DPₓ a` holds `μ`-almost everywhere (the
text's `dB_ξ(P(x)) = (DPₓ⁻¹)^*(db_η(x))` in orthonormal frames). The marking (1.8) itself is not
formalized. -/
theorem sec7_exact_marking {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] {n : ℕ} (a b : Ω → Fin n → ℝ)
    (ha : Measurable a) (hb : Measurable b)
    (ha1 : ∀ ω, ∑ i, a ω i ^ 2 = 1) (hb1 : ∀ ω, ∑ i, b ω i ^ 2 = 1)
    (hA : moment μ a a = (1 / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ))
    (hH : moment μ b b = (1 / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ))
    (DP : Matrix (Fin n) (Fin n) ℝ) (hDP : DP = (n : ℝ) • moment μ b a)
    (hO : DP ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    ∫ ω, ∑ i, (b ω i - (DP *ᵥ a ω) i) ^ 2 ∂μ = 0 ∧
      ∀ᵐ ω ∂μ, b ω = DP *ᵥ a ω :=
  sec7_exact_marking_proved μ a b ha hb ha1 hb1 hA hH DP hDP hO

/-! ## Section 8 -/

/-- Section 8, Part 3, the step from the central limit theorem to (1.10): if probability measures
`ρᵢ` on `ℝ` converge weakly to a probability measure `ν` without atoms (such as `𝒩(0, σ²)`,
`σ > 0`) and the radii `rᵢ` tend to `0`, then `sup_x ρᵢ([x − rᵢ, x + rᵢ]) → 0`. Applied to the
law of `T^{−1/2}(A(γ) − c_ψ ℓ(γ))` under `μ*_{T,Δ,ψ}`, with the enlarged radius
`T^{−1/2}(r(T) + |c_ψ| Δ)` (as `ℓ(γ) ∈ (T, T + Δ]`), this gives (1.10). The Lean statement is the
general measure statement; the central limit theorem itself is not formalized. -/
theorem sec8_small_interval {ι : Type*} {l : Filter ι}
    (ρ : ι → MeasureTheory.ProbabilityMeasure ℝ) (ν : MeasureTheory.ProbabilityMeasure ℝ)
    (hν : ∀ x : ℝ, (ν : MeasureTheory.Measure ℝ) {x} = 0)
    (hρ : Filter.Tendsto ρ l (nhds ν)) (r : ι → ℝ) (hr : Filter.Tendsto r l (nhds 0)) :
    Filter.Tendsto (fun i => ⨆ x : ℝ, (ρ i : MeasureTheory.Measure ℝ) (Metric.closedBall x (r i)))
      l (nhds 0) :=
  sec8_small_interval_proved ρ ν hν hρ r hr

/-! ## Section 6 -/

/-- Section 6: every quadratic form `Q(p) = ∑ aᵢⱼ pᵢ pⱼ` obeys `Λ(Q) = 0`. -/
theorem sec6_witness_quadratic (k : ℕ) (a : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ) :
    witnessΛ k (fun p => ∑ i, ∑ j, a i j * p i * p j) = 0 :=
  sec6_witness_quadratic_proved k a

/-- Section 6: `Λ(2 p₁⁴ / |p|²) = 1`. -/
theorem sec6_witness_quartic (k : ℕ) :
    witnessΛ k (fun p => 2 * p 0 ^ 4 / sqNorm p) = 1 :=
  sec6_witness_quartic_proved k

/-- Equation (6.4): `t⁴/(t² + 4) = t² − 4 + 16/(t² + 4)`, and
`−(s/2) · d³/dt³ [t⁴/(t² + 4)] at t = 1` equals `−(576/625) s`. The Lean statement checks this
computation of the linear coefficient only; that it is the `O(s)` term of
`(C_s)₁₁₁(0, (1, 2, 0, …, 0))` rests on (6.3) and Legendre duality, which are not formalized. -/
theorem eq_6_4 :
    (∀ t : ℝ, t ^ 4 / (t ^ 2 + 4) = t ^ 2 - 4 + 16 / (t ^ 2 + 4)) ∧
    ∀ s : ℝ, -(s / 2) * iteratedDeriv 3 (fun t : ℝ => t ^ 4 / (t ^ 2 + 4)) 1 = -(576 / 625) * s :=
  eq_6_4_proved

/-- Section 6, before (6.6), the local scalar model near `t = 0`: the scalar equation
`ṫ = β t³` (with `β = b(ω)`) is solved by `y(s, t) = t / √(1 − 2βst²)`, and the model
`½((1 + y(s, t))² + 1)` of `H_s(0, (1 + t, ω))` (with `p₁ = 1 + y(s, t)` and `|ω| = 1`) has third
`t`-derivative `6sβ` at `t = 0`, the text's `∂³_{p₁} H_s(0, (1, ω)) = 6 s b(ω)`. The Lean statement
checks the differential equation and the third derivative only; the identification with the
geometric flow `Φ_{−s}` and the final step of (6.6), `D³_v L_s = −D³_p H_s` by Legendre duality,
are not formalized. -/
theorem sec6_third_deriv (β s : ℝ) :
    (∀ t : ℝ, 2 * β * s * t ^ 2 < 1 →
      HasDerivAt (fun σ : ℝ => t / Real.sqrt (1 - 2 * β * σ * t ^ 2))
        (β * (t / Real.sqrt (1 - 2 * β * s * t ^ 2)) ^ 3) s) ∧
    iteratedDeriv 3
        (fun t : ℝ => (1 / 2) * ((1 + t / Real.sqrt (1 - 2 * β * s * t ^ 2)) ^ 2 + 1)) 0 =
      6 * s * β :=
  sec6_third_deriv_proved β s

end AnosovRigidity
