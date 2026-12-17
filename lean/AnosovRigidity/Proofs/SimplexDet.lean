-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

open Filter Topology Finset

noncomputable section
namespace AnosovRigidity

/-! The strict simplex inequality in the barycenter argument.  Work with
the logarithm multiplied by n − 1 to avoid variable real powers. -/

variable {n : ℕ}

private def score (x : Fin n → ℝ) : ℝ :=
  ∑ i, (((n : ℝ) - 1) * Real.log (1 - x i) - Real.log (x i))

private def slopeTerm (N x : ℝ) : ℝ := (N - 1) * (-1 / (1 - x)) - 1 / x

private lemma slope_order {N x y : ℝ} (hn : 3 ≤ N) (hy : 0 < y) (hyx : y < x)
    (hb : x + (N - 1) * y ≤ 1) : slopeTerm N y < slopeTerm N x := by
  have hn' : 0 < N - 2 := by linarith
  have hx : 0 < x := hy.trans hyx
  have hx' : 0 < 1 - x := by nlinarith
  have hy' : 0 < 1 - y := by linarith
  have h : 0 < 1 - x - y - (N - 2) * x * y := by
    apply pos_of_mul_pos_right _ (show 0 ≤ N - 1 by linarith)
    have key := mul_nonneg (show 0 ≤ 1 + (N - 2) * x by positivity)
      (show 0 ≤ 1 - x - (N - 1) * y by linarith)
    nlinarith only [key, mul_pos hn' (pow_pos hx' 2)]
  unfold slopeTerm
  field_simp
  nlinarith only [mul_pos (sub_pos.mpr hyx) h]

private lemma coord_bound {x : Fin n → ℝ} (hs : ∑ i, x i = 1) {r : ℝ}
    (hr : ∀ i, r ≤ x i) (i : Fin n) : x i + ((n : ℝ) - 1) * r ≤ 1 := by
  have h := Finset.sum_le_sum (s := univ) (f := fun k => r + if k = i then x i - r else 0)
    (g := x) (by
      intro k _
      by_cases hk : k = i
      · simp [hk]
      · simpa [hk] using hr k)
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    sum_ite_eq', mem_univ, ite_true, hs] at h
  linarith

private lemma coord_lt {x : Fin n → ℝ} (hn : 3 ≤ n) {r : ℝ} (hr : 0 < r)
    (hs : ∑ i, x i = 1) (h : ∀ i, r ≤ x i) (i : Fin n) : x i < 1 := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith [coord_bound hs h i]

private def direction (i j k : Fin n) : ℝ :=
  (if k = j then 1 else 0) - (if k = i then 1 else 0)

private lemma score_deriv (x : Fin n → ℝ) (hp : ∀ i, 0 < x i)
    (hlt : ∀ i, x i < 1) (i j : Fin n) :
    HasDerivAt (fun t : ℝ => score (fun k => x k + t * direction i j k))
      (slopeTerm n (x j) - slopeTerm n (x i)) 0 := by
  have he : (∑ k, slopeTerm n (x k) * direction i j k) =
      slopeTerm n (x j) - slopeTerm n (x i) := by
    simp [direction, mul_sub, mul_ite, sum_sub_distrib]
  rw [← he]
  unfold score
  apply HasDerivAt.fun_sum
  intro k _
  have hd : HasDerivAt (fun t : ℝ => x k + t * direction i j k) (direction i j k) 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const (direction i j k)).const_add (x k))
  have hlog := hd.log (by simpa using (hp k).ne')
  have hneglog := (hd.const_sub 1).log (by simpa using (sub_pos.mpr (hlt k)).ne')
  convert (hneglog.const_mul ((n : ℝ) - 1)).sub hlog using 1
  simp only [slopeTerm, zero_mul, add_zero]
  ring

private def trimmed (r : ℝ) (n : ℕ) : Set (Fin n → ℝ) :=
  {x | (∀ i, r ≤ x i) ∧ ∑ i, x i = 1}

private lemma minimizer {r : ℝ} (hr : 0 < r) (hn : 3 ≤ n)
    {x : Fin n → ℝ} (hx : x ∈ trimmed r n) (hm : IsMinOn score (trimmed r n) x) :
    ∀ i, x i = 1 / (n : ℝ) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have : NeZero n := ⟨by omega⟩
  obtain ⟨j, _, hj⟩ := univ.exists_min_image x univ_nonempty
  have hmin : ∀ k, x j ≤ x k := fun k => hj k (mem_univ k)
  have hconst : ∀ i, x i = x j := by
    intro i
    refine le_antisymm (le_of_not_gt ?_) (hmin i)
    intro hji
    have hi : i ≠ j := by rintro rfl; exact (lt_irrefl _ hji)
    have hlt := coord_lt hn hr hx.2 hx.1
    have hp := fun k => hr.trans_le (hx.1 k)
    have hneg := slope_order hn' (hp j) hji (coord_bound hx.2 hmin i)
    have hd := score_deriv x hp hlt i j
    have hder := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2
    have hpos : 0 ≤ slopeTerm n (x j) - slopeTerm n (x i) := by
      apply ge_of_tendsto hder
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr hji))] with t ht hti
      change 0 < t at ht
      change t < x i - x j at hti
      rw [slope_def_field, sub_zero]
      apply div_nonneg _ ht.le
      apply sub_nonneg.mpr
      simp only [zero_mul, add_zero]
      apply hm
      constructor
      · intro k
        by_cases hki : k = i
        · subst k
          simp [direction, hi]
          linarith [hx.1 j]
        by_cases hkj : k = j
        · subst k
          simp [direction, hi.symm]
          linarith [hx.1 j]
        simpa [direction, hki, hkj] using hx.1 k
      · simp [direction, sum_add_distrib, mul_sub, sum_sub_distrib, mul_ite, hx.2]
    exact (not_lt_of_ge hpos) (sub_neg.mpr hneg)
  have hs := hx.2
  simp_rw [hconst] at hs
  simp [nsmul_eq_mul] at hs
  intro i
  rw [hconst, eq_div_iff (show (n : ℝ) ≠ 0 by positivity), mul_comm]
  exact hs

private lemma score_min (hn : 3 ≤ n) (x : Fin n → ℝ)
    (hp : ∀ i, 0 < x i) (hs : ∑ i, x i = 1) :
    score (fun _ : Fin n => 1 / (n : ℝ)) ≤ score x ∧
    (score (fun _ : Fin n => 1 / (n : ℝ)) = score x ↔ ∀ i, x i = 1 / (n : ℝ)) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨j, _, hj⟩ := univ.exists_min_image x univ_nonempty
  have hx : x ∈ trimmed (x j) n := ⟨fun k => hj k (mem_univ k), hs⟩
  have hc : IsCompact (trimmed (x j) n) := by
    have he : trimmed (x j) n =
        Set.Icc (fun _ => x j) (fun _ => (1 : ℝ)) ∩ {y : Fin n → ℝ | ∑ i, y i = 1} := by
      ext y
      exact ⟨fun h => ⟨⟨h.1, fun k => (coord_lt hn (hp j) h.2 h.1 k).le⟩, h.2⟩,
        fun h => ⟨h.1.1, h.2⟩⟩
    rw [he]
    exact isCompact_Icc.inter_right (isClosed_eq
      (continuous_finsetSum _ (fun i _ => continuous_apply i)) continuous_const)
  have hcont : ContinuousOn score (trimmed (x j) n) := by
    unfold score
    apply continuousOn_finsetSum
    intro k _
    have ha := (continuous_apply (A := fun _ : Fin n => ℝ) k).continuousOn
      (s := trimmed (x j) n)
    exact (continuousOn_const.mul ((continuousOn_const.sub ha).log
      (fun y hy => (sub_pos.mpr (coord_lt hn (hp j) hy.2 hy.1 k)).ne'))).sub
        (ha.log (fun y hy => ((hp j).trans_le (hy.1 k)).ne'))
  obtain ⟨z, hz, hm⟩ := hc.exists_isMinOn ⟨x, hx⟩ hcont
  have he := funext (minimizer (hp j) hn hz hm)
  subst z
  refine ⟨hm hx, fun h => minimizer (hp j) hn hx ?_, fun h => ?_⟩
  · intro y hy
    exact h.ge.trans (hm hy)
  · rw [funext h]

public lemma simplex_lt_one (hn : 3 ≤ n) {x : Fin n → ℝ} (hp : ∀ i, 0 < x i)
    (hs : ∑ i, x i = 1) (i : Fin n) : x i < 1 := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨j, _, hj⟩ := univ.exists_min_image x univ_nonempty
  exact coord_lt hn (hp j) hs (fun k => hj k (mem_univ k)) i

/-- The normalized product inequality for the positive trace-one simplex,
including its unique equality case. -/
public theorem simplex_proved (n : ℕ) (hn : 3 ≤ n) (x : Fin n → ℝ)
    (hp : ∀ i, 0 < x i) (hs : ∑ i, x i = 1) :
    ((n : ℝ) ^ n)⁻¹ * ((n : ℝ) ^ n * ∏ i, x i) ^ (1 / ((n : ℝ) - 1)) ≤
      ∏ i, ((1 - x i) / ((n : ℝ) - 1)) ∧
    (((n : ℝ) ^ n)⁻¹ * ((n : ℝ) ^ n * ∏ i, x i) ^ (1 / ((n : ℝ) - 1)) =
      ∏ i, ((1 - x i) / ((n : ℝ) - 1)) ↔ ∀ i, x i = 1 / (n : ℝ)) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (0 : ℝ) < n - 1 := by linarith
  have hq := fun i => sub_pos.mpr (simplex_lt_one hn hp hs i)
  have hp' : 0 < ∏ i, x i := Finset.prod_pos fun i _ => hp i
  have hq' : 0 < ∏ i, ((1 - x i) / ((n : ℝ) - 1)) :=
    Finset.prod_pos fun i _ => div_pos (hq i) hn1
  let B := ((n : ℝ) ^ n)⁻¹ * ((n : ℝ) ^ n * ∏ i, x i) ^ (1 / ((n : ℝ) - 1))
  have hb : 0 < B := by unfold B; positivity
  have hd : score x - score (fun _ : Fin n => 1 / (n : ℝ)) =
      ((n : ℝ) - 1) * (Real.log (∏ i, ((1 - x i) / ((n : ℝ) - 1))) - Real.log B) := by
    have hratio : 1 - 1 / (n : ℝ) = ((n : ℝ) - 1) / n := by field_simp
    unfold B score
    rw [Real.log_mul (by positivity) (by positivity), Real.log_inv,
      Real.log_rpow (by positivity), Real.log_mul (by positivity) hp'.ne', Real.log_pow,
      Real.log_prod (fun i _ => (div_pos (hq i) hn1).ne'),
      Real.log_prod (fun i _ => (hp i).ne')]
    simp_rw [hratio, Real.log_div hn1.ne' hn0.ne', Real.log_div one_ne_zero hn0.ne',
      Real.log_one, fun i => Real.log_div (hq i).ne' hn1.ne']
    simp only [sum_sub_distrib, ← Finset.mul_sum, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
    ring
  obtain ⟨hle, he⟩ := score_min hn x hp hs
  refine ⟨(Real.log_le_log_iff hb hq').mp ?_, ?_⟩
  · exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (hd ▸ sub_nonneg.mpr hle) hn1)
  · rw [← sub_eq_zero, ← neg_sub, neg_eq_zero, hd, mul_eq_zero,
      or_iff_right hn1.ne', sub_eq_zero] at he
    rw [← he]
    exact ⟨fun h => congrArg Real.log h.symm, fun h => Real.log_injOn_pos hb hq' h.symm⟩

end AnosovRigidity
