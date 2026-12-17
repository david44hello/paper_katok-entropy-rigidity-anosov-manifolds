-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AnosovRigidity.Defs
public import AnosovRigidity.Proofs.Jacobian
import Mathlib.Analysis.Matrix.Order
import Mathlib.Topology.Instances.Matrix
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Matrix MeasureTheory Filter Topology Finset

noncomputable section
namespace AnosovRigidity

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {a b : Ω → Fin n → ℝ}

omit [MeasurableSpace Ω] in
private lemma coord_le_one (ha1 : ∀ ω, ∑ i, a ω i ^ 2 = 1)
    (ω : Ω) (i : Fin n) : |a ω i| ≤ 1 := by
  have h : a ω i ^ 2 ≤ 1 :=
    (Finset.single_le_sum (f := fun j => a ω j ^ 2) (fun j _ => sq_nonneg _)
      (mem_univ i)).trans_eq (ha1 ω)
  nlinarith [sq_abs (a ω i)]

private lemma integrable_pair {u v : Ω → ℝ} (hu : Measurable u) (hv : Measurable v)
    (bu : ∀ ω, |u ω| ≤ 1) (bv : ∀ ω, |v ω| ≤ 1) :
    Integrable (fun ω => u ω * v ω) μ := by
  apply (integrable_const (1 : ℝ)).mono' (hu.mul hv).aestronglyMeasurable
  filter_upwards with ω
  rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
  exact (mul_le_mul_of_nonneg_right (bu ω) (abs_nonneg (v ω))).trans
    (by simpa using bv ω)

private lemma pair_moment (ha : Measurable a) (hb : Measurable b)
    (ha1 : ∀ ω, ∑ i, a ω i ^ 2 = 1) (hb1 : ∀ ω, ∑ i, b ω i ^ 2 = 1)
    (i j : Fin n) : Integrable (fun ω => a ω i * b ω j) μ :=
  integrable_pair ha.eval hb.eval (fun ω => coord_le_one ha1 ω i)
    (fun ω => coord_le_one hb1 ω j)

private lemma moment_trace (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ha : Measurable a) (ha1 : ∀ ω, ∑ i, a ω i ^ 2 = 1) : (moment μ a a).trace = 1 := by
  change ∑ i, ∫ ω, a ω i * a ω i ∂μ = 1
  rw [← integral_finsetSum _ (fun i _ => pair_moment ha ha ha1 ha1 i i)]
  simp [← sq, ha1]

private lemma gram_psd {ι : Type} [Fintype ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (v : Ω → ι → ℝ) (hv : ∀ i, Measurable fun ω => v ω i)
    (h1 : ∀ ω i, |v ω i| ≤ 1) :
    (Matrix.of fun i j => ∫ ω, v ω i * v ω j ∂μ).PosSemidef := by
  apply posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · ext i j
    simp [mul_comm]
  intro x
  have hint (i j : ι) : Integrable (fun ω => x i * (v ω i * v ω j) * x j) μ :=
    ((integrable_pair (hv i) (hv j) (fun ω => h1 ω i)
      (fun ω => h1 ω j)).const_mul (x i)).mul_const (x j)
  have hn : 0 ≤ ∫ ω, ∑ i, ∑ j, x i * (v ω i * v ω j) * x j ∂μ := by
    apply integral_nonneg
    intro ω
    change 0 ≤ ∑ i, ∑ j, x i * (v ω i * v ω j) * x j
    convert sq_nonneg (∑ i, x i * v ω i) using 1
    rw [sq, Finset.sum_mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint i j))] at hn
  simp only [fun i => integral_finsetSum univ (fun j _ => hint i j), integral_mul_const,
    integral_const_mul] at hn
  simpa only [mulVec, dotProduct, Matrix.of_apply, star_trivial, Finset.mul_sum, mul_assoc] using hn

private lemma block_psd (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ha : Measurable a) (hb : Measurable b)
    (ha1 : ∀ ω, ∑ i, a ω i ^ 2 = 1) (hb1 : ∀ ω, ∑ i, b ω i ^ 2 = 1) :
    (fromBlocks (moment μ b b) (moment μ b a) (moment μ b a)ᵀ (moment μ a a)).PosSemidef := by
  let v (ω : Ω) := Sum.elim (b ω) (a ω)
  have hv : ∀ i, Measurable fun ω => v ω i := by
    rintro (i|i)
    · exact hb.eval
    · exact ha.eval
  have h1 : ∀ ω i, |v ω i| ≤ 1 := by
    rintro ω (i|i)
    · exact coord_le_one hb1 ω i
    · exact coord_le_one ha1 ω i
  convert gram_psd μ v hv h1 using 1
  ext i j
  cases i <;> cases j <;> simp [v, moment, mul_comm]

/-- The covariance determinant bound extends to singular second moments
by perturbing both diagonal blocks before taking the limit. -/
private lemma block_bound {H A C : Matrix (Fin n) (Fin n) ℝ}
    (hs : (fromBlocks H C Cᵀ A).PosSemidef) :
    |C.det| ≤ Real.sqrt (H.det * A.det) := by
  have hH : H.PosSemidef := hs.submatrix Sum.inl
  have hA : A.PosSemidef := hs.submatrix Sum.inr
  have hD (M : Matrix (Fin n) (Fin n) ℝ) :
      Continuous (fun t : ℝ => (t • (1 : Matrix (Fin n) (Fin n) ℝ) + M).det) :=
    (continuous_id'.smul continuous_const |>.add continuous_const).matrix_det
  have ht : Tendsto (fun t : ℝ => Real.sqrt ((t • (1 : Matrix (Fin n) (Fin n) ℝ) + H).det *
      (t • (1 : Matrix (Fin n) (Fin n) ℝ) + A).det)) (𝓝[>] 0) (𝓝 (Real.sqrt (H.det * A.det))) := by
    simpa using ((hD H).mul (hD A)).sqrt.continuousWithinAt
      (x := (0 : ℝ)) (s := Set.Ioi 0) |>.tendsto
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with t ht'
  change 0 < t at ht'
  have h := (PosDef.one (n := Fin n) (R := ℝ)).smul ht'
  apply (covariance_det (C := C) (h.add_posSemidef hH) (h.add_posSemidef hA) ?_).1
  have h' := ((PosDef.one (n := Fin n ⊕ Fin n) (R := ℝ)).smul ht').posSemidef.add hs
  rw [← fromBlocks_one, fromBlocks_smul, fromBlocks_add, smul_zero, zero_add, zero_add] at h'
  exact h'

public theorem eq_7_8_cauchy_schwarz_proved {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] {n : ℕ} (a b : Ω → Fin n → ℝ)
    (ha : Measurable a) (hb : Measurable b)
    (ha1 : ∀ ω, ∑ i, a ω i ^ 2 = 1) (hb1 : ∀ ω, ∑ i, b ω i ^ 2 = 1) :
    |(moment μ b a).det| ≤ Real.sqrt ((moment μ b b).det * (moment μ a a).det) := by
  exact block_bound (block_psd μ ha hb ha1 hb1)

public theorem eq_7_8_proved {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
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
      DP ∈ Matrix.orthogonalGroup (Fin n) ℝ) := by
  have hn : 3 ≤ n ∧ 1 ≤ d := by
    rcases hnd with ⟨rfl, hn⟩ | ⟨rfl, m, hm, rfl⟩ | ⟨rfl, m, hm, rfl⟩ <;> omega
  have hh : 0 < (n : ℝ) + d - 2 := by
    have h : (3 : ℝ) ≤ n := by exact_mod_cast hn.1
    linarith [Nat.cast_nonneg (α := ℝ) d]
  have hk := case2_proved hnd _ hH (moment_trace μ hb hb1) J hJ K hK
  exact jacobian_proved hn.1 _ hh _ _ _ _ _ hA hH (moment_trace μ ha ha1)
    (block_psd μ ha hb ha1 hb1) hKDP hk.1
    (fun e => ⟨hk.2.1.mp e, hk.2.2 (hk.2.1.mp e)⟩)

private lemma expected_cross (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ha : Measurable a) (hb : Measurable b)
    (ha1 : ∀ ω, ∑ i, a ω i ^ 2 = 1) (hb1 : ∀ ω, ∑ i, b ω i ^ 2 = 1)
    (D : Matrix (Fin n) (Fin n) ℝ) :
    Integrable (fun ω => b ω ⬝ᵥ (D *ᵥ a ω)) μ ∧
    (∫ ω, b ω ⬝ᵥ (D *ᵥ a ω) ∂μ) = (moment μ b a * Dᵀ).trace := by
  have h (i j : Fin n) : Integrable (fun ω => (b ω i * a ω j) * D i j) μ :=
    (pair_moment hb ha hb1 ha1 i j).mul_const _
  have he (ω : Ω) : b ω ⬝ᵥ (D *ᵥ a ω) = ∑ i, ∑ j, b ω i * a ω j * D i j := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  simp_rw [he]
  have hi (i : Fin n) := integrable_finsetSum univ (fun j _ => h i j)
  refine ⟨integrable_finsetSum univ (fun i _ => hi i), ?_⟩
  rw [integral_finsetSum univ (fun i _ => hi i)]
  simp only [fun i => integral_finsetSum univ (fun j _ => h i j), integral_mul_const,
    Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, moment, Matrix.of_apply]

omit [MeasurableSpace Ω] in
private lemma distance_sq (x y : Fin n → ℝ) (hx : ∑ i, x i ^ 2 = 1) (hy : ∑ i, y i ^ 2 = 1)
    (D : Matrix (Fin n) (Fin n) ℝ) (hD : Dᵀ * D = 1) :
    ∑ i, (y i - (D *ᵥ x) i) ^ 2 = 2 - 2 * (y ⬝ᵥ (D *ᵥ x)) := by
  have hd : (D *ᵥ x) ⬝ᵥ (D *ᵥ x) = 1 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hD, one_mulVec]
    simpa only [dotProduct, ← sq] using hx
  have hd' : ∑ i, ((D *ᵥ x) i) ^ 2 = 1 := by simpa only [dotProduct, ← sq] using hd
  simp_rw [sub_sq, mul_assoc (2 : ℝ)]
  rw [sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum, hy, hd']
  unfold dotProduct
  ring

public theorem sec7_exact_marking_proved {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] {n : ℕ} (a b : Ω → Fin n → ℝ)
    (ha : Measurable a) (hb : Measurable b)
    (ha1 : ∀ ω, ∑ i, a ω i ^ 2 = 1) (hb1 : ∀ ω, ∑ i, b ω i ^ 2 = 1)
    (hA : moment μ a a = (1 / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ))
    (hH : moment μ b b = (1 / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ))
    (DP : Matrix (Fin n) (Fin n) ℝ) (hDP : DP = (n : ℝ) • moment μ b a)
    (hO : DP ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    ∫ ω, ∑ i, (b ω i - (DP *ᵥ a ω) i) ^ 2 ∂μ = 0 ∧
      ∀ᵐ ω ∂μ, b ω = DP *ᵥ a ω := by
  have h₁ := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hO
  have h₂ := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hO
  obtain ⟨hi, he⟩ := expected_cross μ ha hb ha1 hb1 DP
  have htrace : ((1 / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ)).trace = 1 := by
    rw [← hA]
    exact moment_trace μ ha ha1
  have hn0 : (n : ℝ) ≠ 0 := by
    intro hz
    simp [hz] at htrace
  have hc : moment μ b a = (1 / (n : ℝ)) • DP := by
    rw [hDP, smul_smul, div_mul_cancel₀ _ hn0, one_smul]
  rw [hc, Matrix.smul_mul, h₁, ← hH, moment_trace μ hb hb1] at he
  let f := fun ω => ∑ i, (b ω i - (DP *ᵥ a ω) i) ^ 2
  have hf : f = fun ω => 2 - 2 * (b ω ⬝ᵥ (DP *ᵥ a ω)) :=
    funext fun ω => distance_sq _ _ (ha1 ω) (hb1 ω) DP h₂
  have hfi : Integrable f μ := by
    rw [hf]
    exact (integrable_const _).sub (hi.const_mul _)
  have hf₀ : ∫ ω, f ω ∂μ = 0 := by
    rw [hf, integral_sub (integrable_const _) (hi.const_mul _), integral_const_mul, he]
    simp
  refine ⟨hf₀, ?_⟩
  have hnn : 0 ≤ f := fun ω => Finset.sum_nonneg fun _ _ => sq_nonneg _
  filter_upwards [(integral_eq_zero_iff_of_nonneg hnn hfi).mp hf₀] with ω hω
  apply sub_eq_zero.mp
  apply dotProduct_self_eq_zero.mp
  simpa only [dotProduct, Pi.sub_apply, ← sq, Pi.zero_apply, f] using hω

end AnosovRigidity
