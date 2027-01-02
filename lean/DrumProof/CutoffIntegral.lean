-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.Gaps
public import DrumProof.LogAllowance
public import DrumProof.StationaryBound
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Filter
open scoped Topology

set_option autoImplicit false

/-- A finite positive cutoff on a measurable cost retains positive integrated gain. -/
theorem exists_cutoff_gain {u v : ℝ → ℝ} (hu : Integrable u) (hv : Measurable v)
    (h0 : ∀ x, 0 ≤ u x) (h : 0 < ∫ x, u x) :
    ∃ R : ℝ, 0 < R ∧ Integrable (fun x => if v x ≤ R then u x else 0) ∧
      0 < ∫ x, (if v x ≤ R then u x else 0) := by
  let f := fun R x => if v x ≤ R then u x else 0
  have hi (R : ℝ) : Integrable (f R) := by
    have hs : MeasurableSet {x | v x ≤ R} := measurableSet_le hv measurable_const
    have heq : f R = {x | v x ≤ R}.indicator u := by
      funext x
      simp [f,Set.indicator]
    rw [heq]
    exact hu.indicator hs
  have hlim : Tendsto (fun R => ∫ x, f R x) atTop (𝓝 (∫ x, u x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (F := f) (f := u) u
      (Eventually.of_forall fun R => (hi R).aestronglyMeasurable) ?_ hu ?_
    · refine Eventually.of_forall fun R => Eventually.of_forall fun x => ?_
      by_cases hx : v x ≤ R <;> simp [f,hx,Real.norm_of_nonneg (h0 x),h0 x]
    refine Eventually.of_forall fun x => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (v x)] with R hR
    exact (ite_eq_left hR).symm
  obtain ⟨R,hR,hpos⟩ := ((eventually_gt_atTop (0:ℝ)).and (hlim.eventually (lt_mem_nhds h))).exists
  exact ⟨R,hR,hi R,hpos⟩

/-- Fix the logarithmic scale before choosing the error in the buffer term. -/
theorem choose_error_scales {m : ℕ} {C A E B : ℝ} (hc : 0 < C) (ha : 0 < A)
    (he : 0 < E) (hb : 0 ≤ B) {g : ℝ → ℝ} (hg : Tendsto g (𝓝[>] 0) (𝓝 0)) :
    ∃ t η : ℝ, 0 < t ∧ t ≤ 1/250 ∧ 0 < η ∧ η ≤ 1 ∧
      A*(t*Barrier.logCost (m+3) t)*B + (C + bufferRate t*C) * g η < E := by
  have hAB := add_pos_of_nonneg_of_pos (mul_nonneg ha.le hb) zero_lt_one
  have hs := (Barrier.logCost_small (m+3)).eventually_lt_const (div_pos he hAB)
  obtain ⟨t,⟨ht,ht'⟩,h₁⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioc 0 (1/250) from
    Ioc_mem_nhdsGT (by norm_num)).and hs).exists
  have hlt : A*(t*Barrier.logCost (m+3) t)*B < E := by
    rw [mul_right_comm A]
    have hp := mul_nonneg ht.le (zero_le_one.trans (Barrier.logCost_ge_one (m+3) t))
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hp).trans_lt
      ((lt_div_iff₀' hAB).mp h₁)
  have hC : 0 < C + bufferRate t*C := by unfold bufferRate; positivity
  have hs' := hg.eventually_lt_const (div_pos (sub_pos.mpr hlt) hC)
  obtain ⟨η,⟨hη,hη'⟩,h₂⟩ := ((show ∀ᶠ η in 𝓝[>] (0:ℝ), η ∈ Ioc 0 1 from
    Ioc_mem_nhdsGT zero_lt_one).and hs').exists
  refine ⟨t,η,ht,ht',hη,hη',?_⟩
  rw [add_comm,← lt_sub_iff_add_lt]
  exact (lt_div_iff₀' hC).mp h₂

end DrumProof.Grid.Frequency
