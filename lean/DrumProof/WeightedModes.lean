-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.WallSaving
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Barrier
open MeasureTheory Set Real

private theorem weighted_mode_indicator {a : ℝ} (ha : 0 ≤ a) :
    (Ioo (0:ℝ) 1).indicator (fun t => (1-t) * (if a < 1-t^2 then (1:ℝ) else 0)) =
      (Ioo 0 (√(mass a))).indicator (fun t => 1-t) := by
  have hm : mass a ≤ 1 := max_le (sub_le_self _ ha) zero_le_one
  have hr : √(mass a) ≤ 1 := by simpa using sqrt_le_sqrt hm
  funext t
  by_cases ht : t ∈ Ioo (0:ℝ) 1
  · have he : t ∈ Ioo 0 (√(mass a)) ↔ a < 1-t^2 := by
      rw [mem_Ioo,and_iff_right ht.1,Real.lt_sqrt ht.1.le,mass,lt_max_iff,
        or_iff_left (not_lt.mpr (sq_nonneg t)),lt_sub_comm]
    rw [indicator_of_mem ht]
    simp only [indicator,he,mul_ite,mul_one,mul_zero]
  have hn : t ∉ Ioo 0 (√(mass a)) := fun h => ht ⟨h.1,h.2.trans_le hr⟩
  rw [indicator_of_notMem ht,indicator_of_notMem hn]

/-- The active interval of a mode is empty at and above the cutoff. -/
theorem weighted_mode {a : ℝ} (ha : 0 ≤ a) :
    (∫ t in Ioo (0:ℝ) 1, (1-t) * (if a < 1-t^2 then (1:ℝ) else 0)) =
      √(mass a) - mass a/2 := by
  rw [← integral_indicator measurableSet_Ioo,weighted_mode_indicator ha,
    integral_indicator measurableSet_Ioo,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (sqrt_nonneg _),
    intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (continuous_id'.intervalIntegrable _ _),integral_one,integral_id,
    Real.sq_sqrt (show 0 ≤ mass a from le_max_right _ _)]
  ring

/-- Integrate the weighted strict count by summing the contributions of the modes. -/
theorem weighted_modes {N : ℕ} (v : Fin N → ℝ) (hv : ∀ i, 0 ≤ v i) :
    IntegrableOn (fun t : ℝ =>
      (1-t) * ((Finset.univ.filter (fun i => v i < 1-t^2)).card : ℝ)) (Ioo 0 1) ∧
    (∫ t in Ioo (0:ℝ) 1,
      (1-t) * ((Finset.univ.filter (fun i => v i < 1-t^2)).card : ℝ)) =
      half v - first v/2 := by
  have hi (i : Fin N) : IntegrableOn
      (fun t : ℝ => (1-t) * (if v i < 1-t^2 then (1:ℝ) else 0)) (Ioo 0 1) := by
    rw [← integrable_indicator_iff measurableSet_Ioo,weighted_mode_indicator (hv i),
      integrable_indicator_iff measurableSet_Ioo]
    exact (continuous_const.sub continuous_id).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  simp_rw [Finset.natCast_card_filter,Finset.mul_sum]
  refine ⟨integrable_finsetSum _ (fun i _ => hi i),?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i),half,first,Finset.sum_div,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => weighted_mode (hv i)

end DrumProof.Barrier
