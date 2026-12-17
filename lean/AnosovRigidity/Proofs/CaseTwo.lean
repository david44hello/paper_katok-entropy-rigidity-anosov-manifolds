-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AnosovRigidity.Proofs.MatrixDet
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

open Matrix Finset

noncomputable section
namespace AnosovRigidity

variable {n m : ℕ}

/-! Logarithmic determinant bound for a positive linear combination.
The coefficient of A need not be integral. The other matrices need only
share a determinant. -/

public lemma logdet_mixture {A M : Matrix (Fin n) (Fin n) ℝ}
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) {a h D : ℝ} (ha : 0 < a)
    (hh : h = a + m) (hp : A.PosDef) (hb : ∀ i, (B i).PosDef) (hm : M.PosDef)
    (he : h • M = a • A + ∑ i, B i) (hd : ∀ i, (B i).det = D) :
    a * Real.log A.det + m * Real.log D ≤ h * Real.log M.det := by
  have htr := congrArg (fun X => Matrix.trace (M⁻¹ * X)) he
  simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.nonsing_inv_mul M
    (isUnit_iff_ne_zero.mpr hm.det_pos.ne'), trace_one, Fintype.card_fin, mul_add,
    trace_add, Finset.mul_sum, Matrix.trace_sum] at htr
  have hsum := Finset.sum_le_sum (s := univ) (fun i _ => logdet_support hm (hb i))
  simp only [hd, Finset.sum_sub_distrib, Finset.sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hsum
  have hfirst := mul_le_mul_of_nonneg_left (logdet_support hm hp) ha.le
  subst h
  linarith only [hsum, hfirst, htr]

private lemma entropy_comparison {N a h m x u v : ℝ}
    (ha : 0 < a) (hh0 : 0 < h) (hh : h = a + m) (hr : 2 * (m + 1) ≤ h)
    (hx : N + x ≤ 0) (hu : -N + 1 / a * (N + x) ≤ u)
    (hv : a * u + m * x ≤ h * v) :
    (x - N) / 2 ≤ v ∧ ((x - N) / 2 = v → -N + 1 / a * (N + x) = u) := by
  have hleft : h * ((x - N) / 2) ≤ a * (-N + 1 / a * (N + x)) + m * x := by
    have he : a * (-N + 1 / a * (N + x)) = -a * N + (N + x) := by field_simp
    rw [he]
    subst h
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hr) hx]
  have hmid := add_le_add_left (mul_le_mul_of_nonneg_left hu ha.le) (m * x)
  refine ⟨le_of_mul_le_mul_left (hleft.trans (hmid.trans hv)) hh0, fun he => ?_⟩
  rw [he] at hleft
  exact le_antisymm hu (le_of_mul_le_mul_left (le_of_add_le_add_right
    (hv.trans hleft)) ha)

private lemma orth_conjugate {J H : Matrix (Fin n) (Fin n) ℝ}
    (hJ : J * Jᵀ = 1) (hp : H.PosDef) :
    (J * H * Jᵀ).PosDef ∧ (J * H * Jᵀ).det = H.det := by
  have hd := congrArg Matrix.det hJ
  rw [det_mul, det_transpose, det_one] at hd
  have hu : IsUnit J := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro he
    simp [he] at hd
  constructor
  · rw [← conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.IsUnit.posDef_star_right_conjugate_iff hu).mpr hp
  · rw [det_mul, det_mul, det_transpose, mul_comm J.det, mul_assoc, hd, mul_one]

private lemma case_general (hn : 3 ≤ n) {h : ℝ} (hh : h = (n : ℝ) - 1 + m)
    (hr : 2 * ((m : ℝ) + 1) ≤ h)
    (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.PosDef) (htr : H.trace = 1)
    (J : Fin m → Matrix (Fin n) (Fin n) ℝ) (hJ : ∀ i, J i * (J i)ᵀ = 1)
    (K : Matrix (Fin n) (Fin n) ℝ) (hK : K = 1 - H + ∑ i, J i * H * (J i)ᵀ) :
    (h / Real.sqrt n) ^ n * Real.sqrt H.det ≤ K.det ∧
    ((h / Real.sqrt n) ^ n * Real.sqrt H.det = K.det ↔
      H = (1 / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ)) ∧
    (H = (1 / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) →
      K = (h / n) • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have ha : (0 : ℝ) < n - 1 := by linarith
  have hh0 : 0 < h := hh.symm ▸ add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg m)
  have hpow := pow_pos hn0 n
  have hd := hH.det_pos
  let A := ((n : ℝ) - 1)⁻¹ • (1 - H)
  let B := fun i => J i * H * (J i)ᵀ
  let M := h⁻¹ • K
  have hp : A.PosDef := (complement_pos hn hH htr).smul (inv_pos.mpr ha)
  have hb : ∀ i, (B i).PosDef := fun i => (orth_conjugate (hJ i) hH).1
  have hk : K.PosDef := by
    rw [hK]
    exact (complement_pos hn hH htr).add_posSemidef
      (posSemidef_sum _ fun i _ => (hb i).posSemidef)
  have hm : M.PosDef := hk.smul (inv_pos.mpr hh0)
  have hmix := logdet_mixture B ha hh hp hb hm
    (by simp only [A, M, B, smul_smul, mul_inv_cancel₀ hh0.ne', mul_inv_cancel₀ ha.ne', one_smul, hK])
    (fun i => (orth_conjugate (hJ i) hH).2)
  have h0 : Real.log ((n : ℝ) ^ n) + Real.log H.det ≤ 0 := by
    have bound := Real.log_le_log hd (amgm_det_proved n hn H hH htr).1
    rw [Real.log_inv] at bound
    linarith
  let D := ((n : ℝ) ^ n)⁻¹ * ((n : ℝ) ^ n * H.det) ^ (1 / ((n : ℝ) - 1))
  have hD : 0 < D := by unfold D; positivity
  have hlogD : Real.log D = -Real.log ((n : ℝ) ^ n) +
      1 / ((n : ℝ) - 1) * (Real.log ((n : ℝ) ^ n) + Real.log H.det) := by
    unfold D
    rw [Real.log_mul (by positivity) (by positivity), Real.log_inv,
      Real.log_rpow (by positivity), Real.log_mul hpow.ne' hd.ne']
  have hsimp := simplex_det_proved n hn H hH htr
  have hu := Real.log_le_log hD hsimp.1
  rw [hlogD] at hu
  obtain ⟨hineq, heq⟩ := entropy_comparison ha hh0 hh hr h0 hu hmix
  have hleft : 0 < (h / Real.sqrt n) ^ n * Real.sqrt H.det := by positivity
  have hlogL : Real.log ((h / Real.sqrt n) ^ n * Real.sqrt H.det) =
      n * Real.log h + (Real.log H.det - Real.log ((n : ℝ) ^ n)) / 2 := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_div hh0.ne' (by positivity), Real.log_sqrt hd.le, Real.log_sqrt hn0.le]
    ring
  have hlogM : Real.log M.det = Real.log K.det - n * Real.log h := by
    unfold M
    rw [det_smul, Fintype.card_fin, Real.log_mul (by positivity) hk.det_pos.ne',
      Real.log_pow, Real.log_inv]
    ring
  have scalar : H = (1 / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) →
      K = (h / n) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    intro e
    rw [hK, e]
    simp_rw [Matrix.mul_smul, mul_one, Matrix.smul_mul, hJ, sum_const, card_univ,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    rw [← one_smul ℝ (1 : Matrix (Fin n) (Fin n) ℝ)]
    simp only [smul_smul, mul_one, ← sub_smul, ← add_smul]
    congr 1
    rw [hh]
    field_simp
  refine ⟨(Real.log_le_log_iff hleft hk.det_pos).mp ?_, ⟨fun e => ?_, fun e => ?_⟩, scalar⟩
  · rw [hlogL]
    linarith only [hlogM, hineq]
  · apply hsimp.2.mp
    apply Real.log_injOn_pos hD hp.det_pos
    rw [hlogD]
    apply heq
    rw [e] at hlogL
    linarith only [hlogM, hlogL]
  · apply Real.log_injOn_pos hleft hk.det_pos
    rw [hlogL, scalar e, (amgm_det_proved n hn H hH htr).2.mpr e, det_smul,
      det_one, mul_one, Fintype.card_fin, Real.log_inv, Real.log_pow, Real.log_pow,
      Real.log_div hh0.ne' hn0.ne']
    ring

/-- The determinant bound in the three non-Cayley families, with rigidity. -/
public theorem case2_proved {n d : ℕ}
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
      K = (((n : ℝ) + d - 2) / n) • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  have hdim : 3 ≤ n ∧ 1 ≤ d ∧ 2 * d + 2 ≤ n + d := by
    rcases hnd with ⟨rfl, hn⟩ | ⟨rfl, m, hm, rfl⟩ | ⟨rfl, m, hm, rfl⟩ <;> omega
  have he : ((d - 1 : ℕ) : ℝ) = d - 1 := by rw [Nat.cast_sub hdim.2.1, Nat.cast_one]
  have hr : 2 * (d : ℝ) + 2 ≤ n + (d : ℝ) := by exact_mod_cast hdim.2.2
  exact case_general hdim.1 (by rw [he]; ring) (by rw [he]; linarith) H hH htr J
    (fun i => (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp (hJ i)) K hK

/-- Division algebra dimension divided by the model entropy in the three
non-Cayley families. -/
public theorem d_div_h0_proved :
    (∀ n : ℕ, 3 ≤ n → (1 : ℝ) / ((n : ℝ) - 1) ≤ 1 / 2) ∧
    (∀ m : ℕ, 2 ≤ m → (2 : ℝ) / (2 * (m : ℝ)) ≤ 1 / 2) ∧
    (∀ m : ℕ, 2 ≤ m → (4 : ℝ) / (4 * (m : ℝ) + 2) ≤ 2 / 5) := by
  refine ⟨fun n hn => ?_, fun m hm => ?_, fun m hm => ?_⟩
  · have h : (3 : ℝ) ≤ n := by exact_mod_cast hn
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  · have h : (2 : ℝ) ≤ m := by exact_mod_cast hm
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  · have h : (2 : ℝ) ≤ m := by exact_mod_cast hm
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith

end AnosovRigidity
