-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Definitions

The few objects that the formalized statements name: the coordinate vectors `e₁, e₂` of
`ℝ^(k+2)`, the squared Euclidean norm, and the linear functional `Λ` of Section 6; and the
second-moment matrices `𝔼[u vᵀ]` of Section 7.
-/

@[expose] public section

noncomputable section

namespace AnosovRigidity

/-- The first coordinate vector `e₁` of `ℝ^(k+2)` (index `0`). -/
def e₁ (k : ℕ) : Fin (k + 2) → ℝ := Pi.single (0 : Fin (k + 2)) (1 : ℝ)

/-- The second coordinate vector `e₂` of `ℝ^(k+2)` (index `1`). -/
def e₂ (k : ℕ) : Fin (k + 2) → ℝ := Pi.single (1 : Fin (k + 2)) (1 : ℝ)

/-- The squared Euclidean norm `|p|² = ∑ᵢ pᵢ²`. -/
def sqNorm {n : ℕ} (p : Fin n → ℝ) : ℝ := ∑ i, p i ^ 2

/-- The linear functional of Section 6,
`Λ(u) = u(e₁) + u(e₂) − u((e₁ + e₂)/√2) − u((e₁ − e₂)/√2)`.
It evaluates `u` at four unit vectors only, so it is the paper's functional on functions on the
unit sphere `S^{n-1}` (here `n = k + 2`). -/
def witnessΛ (k : ℕ) (u : (Fin (k + 2) → ℝ) → ℝ) : ℝ :=
  u (e₁ k) + u (e₂ k) - u ((Real.sqrt 2)⁻¹ • (e₁ k + e₂ k))
    - u ((Real.sqrt 2)⁻¹ • (e₁ k - e₂ k))

/-- The second-moment matrix `𝔼[u vᵀ]` under a measure `μ`: its `(i, j)` entry is
`∫ uᵢ vⱼ dμ`. In Section 7, `A = 𝔼[a aᵀ]`, `H = 𝔼[b bᵀ]` and `C = 𝔼[b aᵀ]`. -/
def moment {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) {n : ℕ}
    (u v : Ω → Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∫ ω, u ω i * v ω j ∂μ

end AnosovRigidity
