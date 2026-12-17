-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AnosovRigidity.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

open Filter Topology Finset
noncomputable section
namespace AnosovRigidity

/-- The witness vanishes on every quadratic form, with no symmetry convention needed. -/
public theorem sec6_witness_quadratic_proved (k : ℕ) (a : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ) :
    witnessΛ k (fun p => ∑ i, ∑ j, a i j * p i * p j) = 0 := by
  unfold witnessΛ
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Pi.smul_apply,
    Pi.add_apply, Pi.sub_apply, smul_eq_mul]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  field_simp
  rw [hs]
  ring

private lemma unit_combinations (k : ℕ) :
    sqNorm (e₁ k) = 1 ∧ sqNorm (e₂ k) = 1 ∧
    sqNorm ((Real.sqrt 2)⁻¹ • (e₁ k + e₂ k)) = 1 ∧
    sqNorm ((Real.sqrt 2)⁻¹ • (e₁ k - e₂ k)) = 1 := by
  have hone : sqNorm (e₁ k) = 1 := by simp [sqNorm, e₁, Pi.single_apply, ite_pow]
  have htwo : sqNorm (e₂ k) = 1 := by simp [sqNorm, e₂, Pi.single_apply, ite_pow]
  have hzero (i : Fin (k + 2)) : e₁ k i = 0 ∨ e₂ k i = 0 := by
    by_cases hi : i = 0
    · right
      simp [hi, e₂]
    · left
      simp [hi, e₁]
  have hsum : ∑ i, ((e₁ k i) ^ 2 + (e₂ k i) ^ 2) / 2 = 1 := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib]
    rw [← div_eq_mul_inv]
    change (sqNorm (e₁ k) + sqNorm (e₂ k)) / 2 = 1
    rw [hone, htwo]
    norm_num
  refine ⟨hone, htwo, ?_, ?_⟩ <;>
    apply Eq.trans _ hsum <;>
    apply sum_congr rfl <;>
    intro i _ <;>
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, mul_pow, inv_pow,
      Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)] <;>
    rcases hzero i with h | h <;> rw [h] <;> ring

/-- The witness extracts the linear coefficient of the quartic perturbation. -/
public theorem sec6_witness_quartic_proved (k : ℕ) :
    witnessΛ k (fun p => 2 * p 0 ^ 4 / sqNorm p) = 1 := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := unit_combinations k
  unfold witnessΛ
  simp only [h₁, h₂, h₃, h₄]
  simp [e₁, e₂, inv_pow]
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  rw [show Real.sqrt 2 ^ 4 = 4 by rw [show 4 = 2 * 2 by rfl, pow_mul, hs]; norm_num]
  norm_num

private lemma third_at {f g h : ℝ → ℝ} {t z : ℝ}
    (hf : ∀ᶠ x in 𝓝 t, HasDerivAt f (g x) x)
    (hg : ∀ᶠ x in 𝓝 t, HasDerivAt g (h x) x)
    (hh : HasDerivAt h z t) : iteratedDeriv 3 f t = z := by
  have he₁ : deriv f =ᶠ[𝓝 t] g := hf.mono (fun _ he => he.deriv)
  have he₂ : deriv g =ᶠ[𝓝 t] h := hg.mono (fun _ he => he.deriv)
  change iteratedDeriv (2 + 1) f t = z
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]
  exact ((he₁.deriv.trans he₂).deriv_eq).trans hh.deriv

/-- The third derivative coefficient for the one-parameter deformation. -/
public theorem eq_6_4_proved :
    (∀ t : ℝ, t ^ 4 / (t ^ 2 + 4) = t ^ 2 - 4 + 16 / (t ^ 2 + 4)) ∧
    ∀ s : ℝ, -(s / 2) * iteratedDeriv 3 (fun t : ℝ => t ^ 4 / (t ^ 2 + 4)) 1 = -(576 / 625) * s := by
  constructor
  · intro t
    have hd : 0 < t ^ 2 + 4 := by positivity
    field_simp
    ring
  intro s
  let d (t : ℝ) := t ^ 2 + 4
  let g (t : ℝ) := 2 * t - 32 * t / d t ^ 2
  let h (t : ℝ) := 2 - 32 / d t ^ 2 + 128 * t ^ 2 / d t ^ 3
  have hd (t : ℝ) : 0 < d t := by unfold d; positivity
  have hd' (t : ℝ) : HasDerivAt d (2 * t) t := by
    simpa [d] using (((hasDerivAt_id' t).pow 2).add_const 4)
  have h₃ : iteratedDeriv 3 (fun t : ℝ => t ^ 4 / (t ^ 2 + 4)) 1 = 1152 / 625 := by
    apply third_at (g := g) (h := h)
    · apply Eventually.of_forall
      intro t
      convert ((hasDerivAt_id' t).pow 4).fun_div (hd' t) (hd t).ne' using 1
      unfold g d
      norm_num
      field_simp
      ring
    · apply Eventually.of_forall
      intro t
      have h₂ := ((hasDerivAt_id' t).const_mul 32).fun_div ((hd' t).pow 2)
        (pow_ne_zero 2 (hd t).ne')
      convert ((hasDerivAt_id' t).const_mul 2).sub h₂ using 1
      unfold h d
      norm_num
      field_simp
      ring
    · have h₂ := (hasDerivAt_const (1 : ℝ) (32 : ℝ)).fun_div ((hd' 1).pow 2)
        (pow_ne_zero 2 (hd 1).ne')
      have h₃ := (((hasDerivAt_id' (1 : ℝ)).pow 2).const_mul 128).fun_div ((hd' 1).pow 3)
        (pow_ne_zero 3 (hd 1).ne')
      convert (h₂.const_sub 2).add h₃ using 1
      norm_num [d]
  rw [h₃]
  ring

/-- A local solution of the scalar flow and its exact third derivative in
the initial displacement, valid for arbitrary parameters. -/
public theorem sec6_third_deriv_proved (β s : ℝ) :
    (∀ t : ℝ, 2 * β * s * t ^ 2 < 1 →
      HasDerivAt (fun σ : ℝ => t / Real.sqrt (1 - 2 * β * σ * t ^ 2))
        (β * (t / Real.sqrt (1 - 2 * β * s * t ^ 2)) ^ 3) s) ∧
    iteratedDeriv 3
        (fun t : ℝ => (1 / 2) * ((1 + t / Real.sqrt (1 - 2 * β * s * t ^ 2)) ^ 2 + 1)) 0 =
      6 * s * β := by
  constructor
  · intro t ht
    have hd := sub_pos.mpr ht
    have hp := Real.sqrt_pos_of_pos hd
    have hz := ((((hasDerivAt_id' s).const_mul (2 * β)).mul_const (t ^ 2)).const_sub 1).sqrt hd.ne'
    convert (hasDerivAt_const s t).fun_div hz hp.ne' using 1
    field_simp
    ring
  let c := 2 * β * s
  let z (t : ℝ) := Real.sqrt (1 - c * t ^ 2)
  let y (t : ℝ) := t / z t
  let g (t : ℝ) := (1 + y t) / z t ^ 3
  let h (t : ℝ) := 1 / z t ^ 6 + (1 + y t) * (3 * c * t) / z t ^ 5
  have he : ∀ᶠ t : ℝ in 𝓝 0, 0 < 1 - c * t ^ 2 :=
    (show Continuous (fun t : ℝ => 1 - c * t ^ 2) from
      continuous_const.sub (continuous_const.mul (continuous_id'.pow 2))).continuousAt.eventually
          (lt_mem_nhds (by norm_num))
  have hp (t : ℝ) (ht : 0 < 1 - c * t ^ 2) : 0 < z t := Real.sqrt_pos_of_pos ht
  have hz (t : ℝ) (ht : 0 < 1 - c * t ^ 2) :
      HasDerivAt z (-(c * t) / z t) t := by
    convert ((((hasDerivAt_id' t).pow 2).const_mul c).const_sub 1).sqrt ht.ne' using 1
    unfold z
    norm_num
    ring
  have hy (t : ℝ) (ht : 0 < 1 - c * t ^ 2) :
      HasDerivAt y (1 / z t ^ 3) t := by
    have hpos := hp t ht
    have hsq : z t ^ 2 = 1 - c * t ^ 2 := Real.sq_sqrt ht.le
    convert (hasDerivAt_id' t).fun_div (hz t ht) hpos.ne' using 1
    field_simp
    nlinarith only [hsq]
  apply third_at (g := g) (h := h)
  · filter_upwards [he] with t ht
    convert ((((hy t ht).const_add 1).pow 2).add_const 1).const_mul (1 / 2) using 1
    unfold g
    norm_num
    ring
  · filter_upwards [he] with t ht
    have ht' := hp t ht
    convert ((hy t ht).const_add 1).fun_div ((hz t ht).pow 3) (pow_ne_zero 3 ht'.ne') using 1
    unfold h
    norm_num
    field_simp
    ring
  · have ht : 0 < 1 - c * (0 : ℝ) ^ 2 := by norm_num
    have hz' := hz 0 ht
    have h₁ := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_div (hz'.pow 6)
      (pow_ne_zero 6 (hp 0 ht).ne')
    have h₂ := (((hy 0 ht).const_add 1).mul ((hasDerivAt_id' 0).const_mul (3 * c))).fun_div
      (hz'.pow 5) (pow_ne_zero 5 (hp 0 ht).ne')
    convert h₁.add h₂ using 1
    norm_num [y, z, c]
    ring

end AnosovRigidity
