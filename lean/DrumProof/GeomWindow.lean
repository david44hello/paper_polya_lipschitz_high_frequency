-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.GeomVertical
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency.Geom
open Set MeasureTheory Filter Metric
open scoped ENNReal InnerProductSpace Topology

set_option autoImplicit false

/-- A transverse plane limit gives uniformly small mass in thin windows
for all sufficiently large dilations and all nearby directions. -/
theorem PlaneLimit.window_small {d : ℕ} {p v e : E d}
    {μ : Measure (E d)} [IsFiniteMeasure μ] (h : PlaneLimit μ p v)
    (he : ‖e‖ = 1) (hp : proj e v ≠ 0) {R a : ℝ} (hr : 0 < R) (ha : 0 < a) :
    ∃ s : ℝ, 0 < s ∧ ∀ᶠ z : ℝ × E d in atTop ×ˢ 𝓝 e,
      ∀ b : ℝ, b ≤ s → scaledMass μ p z.1 (innerWindow z.2 R b) < a := by
  obtain ⟨α,hα,hnull,hlim⟩ := h
  have hsub (t : ℝ) : window e R t ⊆ closedBall 0 R :=
    fun _ hx => mem_closedBall_zero_iff.mpr hx.1
  have hc (t : ℝ) : IsCompact (window e R t) := by
    refine (isCompact_closedBall _ _).of_isClosed_subset ?_ (hsub t)
    exact (isClosed_le continuous_norm continuous_const).inter
      (isClosed_le (show Continuous (fun x => |⟪x,e⟫_ℝ|) by fun_prop) continuous_const)
  have hz : Tendsto (fun t => α (window e R t)) (𝓝[>] 0) (𝓝 (α ∅)) := by
    refine tendsto_measure_of_ae_tendsto_indicator _ MeasurableSet.empty
      (fun t => (hc t).measurableSet) measurableSet_closedBall measure_closedBall_lt_top.ne
      (Eventually.of_forall hsub) ?_
    have hne : ∀ᵐ x ∂α, ⟪x,e⟫_ℝ ≠ 0 := measure_eq_zero_iff_ae_notMem.mp (hnull e he hp)
    filter_upwards [hne] with x hx
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (abs_pos.mpr hx))] with t ht
    exact iff_of_false (fun h => (mem_Iio.mp ht).not_ge h.2) (notMem_empty _)
  rw [measure_empty] at hz
  have hm : Tendsto (fun t => α.real (window e R t)) (𝓝[>] 0) (𝓝 0) := by
    rw [← ENNReal.toReal_zero]
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hz
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,ha'⟩ := (hpos.and (hm.eventually (gt_mem_nhds ha))).exists
  refine ⟨t/2,half_pos ht,?_⟩
  have hnear : ∀ᶠ u in 𝓝 e, dist u e < t/2/R := ball_mem_nhds e (div_pos (half_pos ht) hr)
  filter_upwards [(hlim _ (hc t) a ha').prod_inl (𝓝 e),
    (eventually_ge_atTop (0 : ℝ)).prod_inl (𝓝 e), hnear.prod_inr atTop] with z hz hk hu
  intro b hb
  rw [dist_comm,dist_eq_norm,lt_div_iff₀ hr,mul_comm] at hu
  have hin : innerWindow z.2 R b ⊆ window e R t := by
    rintro x ⟨hx,hy⟩
    refine ⟨hx.le,?_⟩
    calc
      |⟪x,e⟫_ℝ| ≤ |⟪x,e⟫_ℝ - ⟪x,z.2⟫_ℝ| + |⟪x,z.2⟫_ℝ| :=
        sub_le_iff_le_add.mp (abs_sub_abs_le_abs_sub _ _)
      _ ≤ R * ‖e-z.2‖ + t/2 := by
        rw [← inner_sub_right]
        exact add_le_add ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right hx.le (norm_nonneg _))) (hy.le.trans hb)
      _ ≤ t/2 + t/2 := add_le_add_left hu.le _
      _ = t := add_halves t
  refine lt_of_le_of_lt ?_ hz
  exact mul_le_mul_of_nonneg_left
    (measureReal_mono (fun _ hx => hin hx) (measure_ne_top _ _)) (pow_nonneg hk _)

end DrumProof.Grid.Frequency.Geom
