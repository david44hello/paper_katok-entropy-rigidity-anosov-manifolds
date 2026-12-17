-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AnosovRigidity.Proofs.CaseTwo
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Matrix
open scoped MatrixOrder
noncomputable section
namespace AnosovRigidity

variable {n : ℕ}

/-- Strict monotonicity of determinant in the positive definite cone. -/
private lemma det_order {A B : Matrix (Fin n) (Fin n) ℝ}
    (ha : A.PosDef) (hb : B.PosDef) (hs : (A - B).PosSemidef) :
    B.det ≤ A.det ∧ (B.det = A.det → A = B) := by
  let R := CFC.sqrt A⁻¹
  have hr : Rᴴ = R := (CFC.sqrt_nonneg A⁻¹).posSemidef.isHermitian.eq
  have hr' : R * R = A⁻¹ := CFC.sqrt_mul_sqrt_self _ ha.inv.posSemidef.nonneg
  have hu : IsUnit R := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro he
    have hd := congrArg Matrix.det hr'
    rw [det_mul, he, zero_mul] at hd
    exact ha.inv.det_pos.ne hd
  have ht := hs.conjTranspose_mul_mul_same R
  rw [hr] at ht
  have htr := ht.trace_nonneg
  rw [trace_mul_cycle, hr', mul_sub, nonsing_inv_mul A (isUnit_iff_ne_zero.mpr ha.det_pos.ne'),
    trace_sub, trace_one, Fintype.card_fin] at htr
  have hl := logdet_support ha hb
  constructor
  · exact (Real.log_le_log_iff hb.det_pos ha.det_pos).mp (by linarith)
  · intro e
    rw [e] at hl
    have ht0 : (R * (A - B) * R).trace = 0 := by
      rw [trace_mul_cycle, hr', mul_sub, nonsing_inv_mul A (isUnit_iff_ne_zero.mpr ha.det_pos.ne'),
        trace_sub, trace_one, Fintype.card_fin]
      linarith
    apply sub_eq_zero.mp
    apply hu.mul_left_cancel
    apply hu.mul_right_cancel
    rw [ht.trace_eq_zero_iff.mp ht0, mul_zero, zero_mul]

/-- The covariance determinant inequality including the equality condition.
The block is the second moment matrix of the pair of random vectors. -/
public lemma covariance_det {H A C : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosDef) (hA : A.PosDef) (hcov : (fromBlocks H C Cᵀ A).PosSemidef) :
    |C.det| ≤ Real.sqrt (H.det * A.det) ∧
    (|C.det| = Real.sqrt (H.det * A.det) → A = Cᵀ * H⁻¹ * C) := by
  by_cases hz : C.det = 0
  · have hp := Real.sqrt_pos_of_pos (mul_pos hH.det_pos hA.det_pos)
    rw [hz, abs_zero]
    exact ⟨hp.le, fun e => (hp.ne e).elim⟩
  have hC : IsUnit C := C.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hz)
  have hb := hH.inv.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.mpr hC)
  obtain ⟨hinv⟩ := hH.isUnit.nonempty_invertible
  rw [← conjTranspose_eq_transpose_of_trivial] at hcov ⊢
  have hs := (PosDef.fromBlocks₁₁ C A hH).mp hcov
  obtain ⟨hle, he⟩ := det_order hA hb hs
  have hd : (Cᴴ * H⁻¹ * C).det = |C.det| ^ 2 / H.det := by
    rw [det_mul, det_mul, det_conjTranspose, star_trivial, det_nonsing_inv,
      Ring.inverse_eq_inv, sq_abs, div_eq_mul_inv]
    ring
  rw [hd] at hle he
  rw [mul_comm H.det]
  refine ⟨Real.le_sqrt_of_sq_le ((div_le_iff₀ hH.det_pos).mp hle), fun e => he ?_⟩
  rw [div_eq_iff hH.det_pos.ne', e, Real.sq_sqrt (mul_pos hA.det_pos hH.det_pos).le]

/-- The pointwise barycenter Jacobian estimate and its orthogonality
conclusion. The target determinant bound and its equality conditions are
explicit inputs, allowing either target geometry. -/
public theorem jacobian_proved {n : ℕ} (hn : 3 ≤ n) (h : ℝ) (hh : 0 < h)
    (A H C K D : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) (hH : H.PosDef)
    (ht : A.trace = 1) (hcov : (fromBlocks H C Cᵀ A).PosSemidef)
    (hD : K * D = h • C)
    (hk : (h / Real.sqrt n) ^ n * Real.sqrt H.det ≤ K.det)
    (hke : (h / Real.sqrt n) ^ n * Real.sqrt H.det = K.det →
      H = (1 / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) ∧
      K = (h / n) • (1 : Matrix (Fin n) (Fin n) ℝ)) :
    |D.det| ≤ 1 ∧
    (|D.det| = 1 →
      A = (1 / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) ∧
      H = (1 / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) ∧
      K = (h / n) • (1 : Matrix (Fin n) (Fin n) ℝ) ∧
      D = (n : ℝ) • C ∧ D ∈ Matrix.orthogonalGroup (Fin n) ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hdet := hH.det_pos
  have hk0 : 0 < K.det := lt_of_lt_of_le (by positivity) hk
  have hd := congrArg Matrix.det hD
  rw [det_mul, det_smul, Fintype.card_fin] at hd
  have he : K.det * |D.det| = h ^ n * |C.det| := by
    simpa only [abs_mul, abs_of_pos hk0, abs_of_pos (pow_pos hh n)] using congrArg abs hd
  obtain ⟨hc, hc'⟩ := covariance_det hH hA hcov
  obtain ⟨ha, ha'⟩ := amgm_det_proved n hn A hA ht
  have hroot : Real.sqrt ((n : ℝ) ^ n) = (Real.sqrt n) ^ n := by
    rw [← abs_of_nonneg (pow_nonneg (Real.sqrt_nonneg n) n), ← Real.sqrt_sq_eq_abs,
      ← pow_mul, mul_comm n, pow_mul, Real.sq_sqrt hn0.le]
  have hlast : h ^ n * Real.sqrt (H.det * ((n : ℝ) ^ n)⁻¹) =
      (h / Real.sqrt n) ^ n * Real.sqrt H.det := by
    rw [Real.sqrt_mul hdet.le, Real.sqrt_inv, hroot, div_pow, div_eq_mul_inv]
    ring
  have hmid := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ha hdet.le)
  have h₁ := mul_le_mul_of_nonneg_left hc (pow_pos hh n).le
  have h₂ := mul_le_mul_of_nonneg_left hmid (pow_pos hh n).le
  have hchain := he.trans_le (h₁.trans (h₂.trans (hlast.trans_le hk)))
  refine ⟨le_of_mul_le_mul_left (by simpa using hchain) hk0, fun eq => ?_⟩
  rw [eq, mul_one] at he
  have hrev := (he.trans_le (h₁.trans h₂)).trans_eq hlast
  obtain ⟨eH, eK⟩ := hke (le_antisymm hk hrev)
  have ee := le_antisymm (hc.trans hmid)
    (le_of_mul_le_mul_left ((hlast.trans_le hk).trans_eq he) (pow_pos hh n))
  have eC := hc' (le_antisymm hc (hmid.trans_eq ee.symm))
  have eA : A = (1 / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    apply ha'.mp
    apply mul_left_cancel₀ hdet.ne'
    have heq := congrArg (fun x : ℝ => x ^ 2) (le_antisymm hmid (ee.symm.trans_le hc))
    simpa only [Real.sq_sqrt (mul_pos hdet hA.det_pos).le,
      Real.sq_sqrt (mul_pos hdet (inv_pos.mpr (pow_pos hn0 n))).le] using heq
  have eD : D = (n : ℝ) • C := by
    apply (Matrix.isUnit_iff_isUnit_det _ |>.mpr (isUnit_iff_ne_zero.mpr hk0.ne')).mul_left_cancel
    rw [hD, eK, Matrix.smul_mul, one_mul, smul_smul, div_mul_cancel₀ _ hn0.ne']
  refine ⟨eA, eH, eK, eD, (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mpr ?_⟩
  have eHi : H⁻¹ = (n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    apply Matrix.inv_eq_right_inv
    rw [eH, Matrix.smul_mul, one_mul, smul_smul, div_mul_cancel₀ _ hn0.ne', one_smul]
  rw [eHi, Matrix.mul_smul, mul_one, Matrix.smul_mul] at eC
  rw [eD, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← eC,
      eA, smul_smul, one_div, mul_inv_cancel₀ hn0.ne', one_smul]

end AnosovRigidity
