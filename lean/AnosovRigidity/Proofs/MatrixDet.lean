-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AnosovRigidity.Proofs.SimplexDet
public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

open Matrix Finset
open scoped MatrixOrder
noncomputable section
namespace AnosovRigidity

variable {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}

private lemma constant_spectrum (h : H.IsHermitian) (c : ℝ) :
    (∀ i, h.eigenvalues i = c) ↔ H = c • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have hd : diagonal (fun _ : Fin n => c) = c • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  let U := Unitary.conjStarAlgAut ℝ _ (star h.eigenvectorUnitary)
  have hu : U H = diagonal h.eigenvalues := by
    simpa [U, Function.comp_def] using h.conjStarAlgAut_star_eigenvectorUnitary
  have hf : Function.Injective (fun X => U X) := U.injective
  rw [← hf.eq_iff, hu, map_smul, map_one, ← hd, diagonal_injective.eq_iff]
  exact funext_iff.symm

private lemma eigen_sum (h : H.IsHermitian) : ∑ i, h.eigenvalues i = H.trace := by
  simpa using h.trace_eq_sum_eigenvalues.symm

private lemma eigen_prod (h : H.IsHermitian) : ∏ i, h.eigenvalues i = H.det := by
  simpa using h.det_eq_prod_eigenvalues.symm

public lemma complement_pos (hn : 3 ≤ n) (h : H.PosDef) (ht : H.trace = 1) :
    (1 - H).PosDef := by
  let U := Unitary.conjStarAlgAut ℝ _ (star h.1.eigenvectorUnitary)
  have hu : U H = diagonal h.1.eigenvalues := by
    simpa [U, Function.comp_def] using h.1.conjStarAlgAut_star_eigenvectorUnitary
  suffices (U (1 - H)).PosDef by
    unfold U at this
    rw [Unitary.conjStarAlgAut_apply,
      Matrix.IsUnit.posDef_star_right_conjugate_iff Unitary.isUnit_coe] at this
    exact this
  rw [map_sub, map_one, hu, ← diagonal_one, diagonal_sub]
  exact PosDef.diagonal fun i =>
    sub_pos.mpr (simplex_lt_one hn h.eigenvalues_pos ((eigen_sum h.1).trans ht) i)

/-- The simplex determinant inequality for a real positive definite matrix of trace one. -/
public theorem simplex_det_proved (n : ℕ) (hn : 3 ≤ n) (H : Matrix (Fin n) (Fin n) ℝ)
    (h : H.PosDef) (ht : H.trace = 1) :
    ((n : ℝ) ^ n)⁻¹ * ((n : ℝ) ^ n * H.det) ^ (1 / ((n : ℝ) - 1)) ≤
      (((n : ℝ) - 1)⁻¹ • (1 - H)).det ∧
    (((n : ℝ) ^ n)⁻¹ * ((n : ℝ) ^ n * H.det) ^ (1 / ((n : ℝ) - 1)) =
      (((n : ℝ) - 1)⁻¹ • (1 - H)).det ↔ H = (1 / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  have he : (1 - H).det = ∏ i, (1 - h.1.eigenvalues i) := by
    simpa [h.1.charpoly_eq, Polynomial.eval_prod] using (eval_charpoly H 1).symm
  have he' : (∏ i, (1 - h.1.eigenvalues i) / ((n : ℝ) - 1)) =
      (((n : ℝ) - 1)⁻¹ • (1 - H)).det := by
    rw [prod_div_distrib, prod_const, det_smul, he, inv_pow, div_eq_mul_inv,
      mul_comm, card_univ]
  have hsimplex := simplex_proved n hn h.1.eigenvalues h.eigenvalues_pos
    ((eigen_sum h.1).trans ht)
  rw [he', eigen_prod, constant_spectrum] at hsimplex
  exact hsimplex

private lemma logdet_trace (h : H.PosDef) :
    Real.log H.det ≤ H.trace - n ∧ (Real.log H.det = H.trace - n → H = 1) := by
  have hle := fun i (_ : i ∈ univ) => Real.log_le_sub_one_of_pos (h.eigenvalues_pos i)
  have hid : H.trace - n = ∑ i, (h.1.eigenvalues i - 1) := by
    rw [sum_sub_distrib, eigen_sum]
    simp
  rw [hid, ← eigen_prod h.1, Real.log_prod (fun i _ => (h.eigenvalues_pos i).ne')]
  refine ⟨sum_le_sum hle, fun he => ?_⟩
  have hall : ∀ i, h.1.eigenvalues i = 1 := by
    intro i
    by_contra hi
    exact (Real.log_lt_sub_one_of_pos (h.eigenvalues_pos i) hi).ne
      ((sum_eq_sum_iff_of_le hle).mp he i (mem_univ _))
  simpa using (constant_spectrum h.1 1).mp hall

/-- Trace-one determinant bound and its equality case. -/
public theorem amgm_det_proved (n : ℕ) (hn : 3 ≤ n) (H : Matrix (Fin n) (Fin n) ℝ)
    (h : H.PosDef) (ht : H.trace = 1) :
    H.det ≤ ((n : ℝ) ^ n)⁻¹ ∧
    (H.det = ((n : ℝ) ^ n)⁻¹ ↔ H = (1 / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hpow := pow_pos hn0 n
  have hl := logdet_trace (h.smul hn0)
  rw [trace_smul, ht, smul_eq_mul, mul_one, sub_self, det_smul, Fintype.card_fin] at hl
  refine ⟨?_, fun he => ?_, fun he => ?_⟩
  · rw [← one_div, le_div_iff₀ hpow, mul_comm]
    apply (Real.log_le_log_iff (mul_pos hpow h.det_pos) one_pos).mp
    simpa using hl.1
  · have he' := hl.2 (by rw [he, mul_inv_cancel₀ hpow.ne', Real.log_one])
    rw [← he', smul_smul, one_div, inv_mul_cancel₀ hn0.ne', one_smul]
  · rw [he, det_smul, Fintype.card_fin, det_one, mul_one, one_div, inv_pow]

/-- The affine upper support for the logarithmic determinant.
Conjugate by the positive square root of the inverse base matrix. -/
public theorem logdet_support {M X : Matrix (Fin n) (Fin n) ℝ}
    (hm : M.PosDef) (hx : X.PosDef) :
    Real.log X.det - Real.log M.det ≤ (M⁻¹ * X).trace - n := by
  let B := CFC.sqrt M⁻¹
  have hB : Bᴴ = B := (CFC.sqrt_nonneg M⁻¹).posSemidef.isHermitian.eq
  have hBB : B * B = M⁻¹ := CFC.sqrt_mul_sqrt_self _ hm.inv.posSemidef.nonneg
  have hb : IsUnit B := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro he
    have he' := congrArg Matrix.det hBB
    rw [det_mul, he, zero_mul] at he'
    exact hm.inv.det_pos.ne he'
  have hp := hx.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.mpr hb)
  have hdet : (Bᴴ * X * B).det = X.det / M.det := by
    rw [hB, det_mul, det_mul, mul_comm B.det, mul_assoc, ← det_mul, hBB,
      det_nonsing_inv, Ring.inverse_eq_inv, div_eq_mul_inv]
  have h := (logdet_trace hp).1
  rw [hdet, Real.log_div hx.det_pos.ne' hm.det_pos.ne', hB, trace_mul_cycle, hBB] at h
  exact h

end AnosovRigidity
