-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Tactic.Linarith

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal
namespace AnosovRigidity

/-- Uniform absence of concentration in shrinking closed intervals.
Portmanteau controls a fixed closed neighborhood of each center. Compactness
makes this uniform on bounded sets, and one more closed set controls the tails. -/
public theorem sec8_small_interval_proved {ι : Type*} {l : Filter ι}
    (ρ : ι → MeasureTheory.ProbabilityMeasure ℝ) (ν : MeasureTheory.ProbabilityMeasure ℝ)
    (hν : ∀ x : ℝ, (ν : MeasureTheory.Measure ℝ) {x} = 0)
    (hρ : Filter.Tendsto ρ l (nhds ν)) (r : ι → ℝ) (hr : Filter.Tendsto r l (nhds 0)) :
    Filter.Tendsto (fun i => ⨆ x : ℝ, (ρ i : MeasureTheory.Measure ℝ) (Metric.closedBall x (r i)))
      l (nhds 0) := by
  refine ENNReal.tendsto_nhds_zero.mpr ?_
  intro ε hε
  have hclosed {F : Set ℝ} (hc : IsClosed F) (hF : (ν : Measure ℝ) F < ε) :
      ∀ᶠ i in l, (ρ i : Measure ℝ) F < ε :=
    eventually_lt_of_limsup_lt
      ((ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hρ hc).trans_lt hF)
  obtain ⟨K, _, hK, hsmall⟩ := MeasurableSet.exists_isCompact_sdiff_lt MeasurableSet.univ
    (measure_ne_top (ν : Measure ℝ) _) hε.ne'
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball 0
  have htail : ∀ᶠ i in l, (ρ i : Measure ℝ) (ball (0 : ℝ) R)ᶜ < ε := by
    apply hclosed isOpen_ball.isClosed_compl
    have hsub : (ball (0 : ℝ) R)ᶜ ⊆ Set.univ \ K :=
      fun _ hy => ⟨mem_univ _, fun hk => hy (hR hk)⟩
    exact (measure_mono hsub).trans_lt hsmall
  have hbounded : ∀ᶠ i in l, ∀ x ∈ closedBall (0 : ℝ) (R + 1),
      (ρ i : Measure ℝ) (closedBall x (r i)) ≤ ε := by
    apply (isCompact_closedBall (0 : ℝ) (R + 1)).induction_on
      (p := fun S => ∀ᶠ i in l, ∀ x ∈ S, (ρ i : Measure ℝ) (closedBall x (r i)) ≤ ε)
    · simp
    · intro S T hST hT
      exact hT.mono (fun _ hi x hx => hi x (hST hx))
    · intro S T hS hT
      filter_upwards [hS, hT] with i hi hj x hx
      exact hx.elim (hi x) (hj x)
    · intro x _
      obtain ⟨U, hx, hu, hμ⟩ := Set.exists_isOpen_lt_of_lt {x} ε
        (μ := (ν : Measure ℝ)) (by rw [hν x]; exact hε)
      obtain ⟨δ, hδ, hsub⟩ := nhds_basis_closedBall.mem_iff.mp
        (hu.mem_nhds (hx (mem_singleton x)))
      have hhalf := half_pos hδ
      refine ⟨ball x (δ / 2), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hhalf), ?_⟩
      filter_upwards [hr.eventually_lt_const hhalf,
        hclosed isClosed_closedBall ((measure_mono hsub).trans_lt hμ)] with i hi hm y hy
      apply le_trans _ hm.le
      apply measure_mono
      exact closedBall_subset_closedBall' (by linarith [mem_ball.mp hy])
  filter_upwards [htail, hbounded, hr.eventually_lt_const one_pos] with i ht hb hr'
  apply iSup_le
  intro x
  by_cases hx : x ∈ closedBall (0 : ℝ) (R + 1)
  · exact hb x hx
  apply le_trans _ ht.le
  apply measure_mono
  intro y hy
  change y ∉ ball (0 : ℝ) R
  intro h
  exact hx (mem_closedBall.mpr (by
    linarith [dist_triangle x y 0, dist_comm x y, mem_closedBall.mp hy, mem_ball.mp h]))

end AnosovRigidity
