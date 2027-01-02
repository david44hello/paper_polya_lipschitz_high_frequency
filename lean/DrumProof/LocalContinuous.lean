-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.LocalWindow
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped Topology symmDiff

set_option autoImplicit false

namespace Local

/-- Moving the center of a ball varies the cut continuously in physical L². -/
theorem cut_continuous {m : ℕ} [NeZero m] (u : RealSpace m) {R : ℝ} (hr : 0 < R) :
    Continuous (fun x => cut x R u) := by
  rw [continuous_iff_continuousAt]
  intro x
  let f := fun z => ‖u z‖^2
  let F := fun y => (ball y R ∆ ball x R).indicator f
  have hi : Integrable f := (Lp.memLp u).norm.integrable_sq
  have hc (y : E m) : ⇑(cut y R u) =ᵐ[volume] (ball y R).indicator u :=
    mask_ae measurableSet_ball u
  have he (y : E m) : ‖cut y R u - cut x R u‖^2 = ∫ z, F y z := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (cut y R u) (cut x R u),hc y,hc x] with z hs hy hx
    rw [real_inner_self_eq_norm_sq,hs,Pi.sub_apply,hy,hx]
    by_cases hz : z ∈ ball y R <;> by_cases hz' : z ∈ ball x R <;>
      simp [F,f,Set.mem_symmDiff,hz,hz']
  have ht : Tendsto (fun y => ∫ z, F y z) (𝓝 x) (𝓝 (∫ _ : E m, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (F := F) (f := fun _ => 0)
      (fun z => ‖f z‖) ?_ ?_ hi.norm ?_
    · exact Eventually.of_forall fun y =>
        (hi.indicator (measurableSet_ball.symmDiff measurableSet_ball)).aestronglyMeasurable
    · exact Eventually.of_forall fun y => Eventually.of_forall fun z =>
        norm_indicator_le_norm_self f z
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp
      (Measure.addHaar_sphere_of_ne_zero volume x hr.ne')] with z hz
    have hd : Tendsto (fun y => dist z y) (𝓝 x) (𝓝 (dist z x)) :=
      tendsto_const_nhds.dist tendsto_id
    refine tendsto_const_nhds.congr' ?_
    rcases (show dist z x ≠ R from hz).lt_or_gt with h | h
    · filter_upwards [hd.eventually_lt_const h] with y hy
      simp [F,Set.mem_symmDiff,mem_ball,h,hy]
    filter_upwards [hd.eventually_const_lt h] with y hy
    simp [F,Set.mem_symmDiff,mem_ball,h.not_gt,hy.not_gt]
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  simpa only [dist_eq_norm,← he,sqrt_sq (norm_nonneg _),integral_zero,sqrt_zero] using ht.sqrt

theorem cost_continuous {m : ℕ} [NeZero m] (T : Operator m) {R : ℝ} (hr : 0 < R)
    (u : RealSpace m) : Continuous (cost T R u) :=
  ((T.continuous.comp (cut_continuous u hr)).sub (cut_continuous (T u) hr)).norm.pow 2

end Local

end DrumProof.Grid.Frequency
