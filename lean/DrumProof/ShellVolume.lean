-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.LeakIntegral
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open MeasureTheory Set Real Filter Metric

variable {m : ℕ}

def shellPrice (m : ℕ) := vol (ball (0:E m) 1) * m * radius^(m-1) * √(4*π)
def rim (y : E m) := ball (0:E m) radius \ ball 0 (max 0 (radius-‖y‖))

theorem shellPrice_nonneg (m : ℕ) : 0 ≤ shellPrice m := by
  have := radius_pos
  have := vol_nonneg (ball (0:E m) 1)
  unfold shellPrice
  positivity

theorem rim_volume (hm : 1 ≤ m) (y : E m) :
    vol (rim y) ≤ vol (ball (0:E m) 1) * m * radius^(m-1) * ‖y‖ := by
  let b := max 0 (radius-‖y‖)
  have hp := radius_pos
  have hb : 0 ≤ b := le_max_left _ _
  have hl : b ≤ radius := max_le hp.le (sub_le_self _ (norm_nonneg _))
  have hu : radius-b ≤ ‖y‖ := by linarith only [show radius-‖y‖ ≤ b from le_max_right _ _]
  have hv : vol (rim y) = vol (ball (0:E m) radius) - vol (ball (0:E m) b) :=
    measureReal_sdiff (ball_subset_ball hl) measurableSet_ball measure_ball_lt_top.ne
  have he := (le_abs_self (radius^m-b^m)).trans (abs_pow_sub_pow_le radius b m)
  rw [abs_of_nonneg (sub_nonneg.mpr hl),abs_of_pos hp,abs_of_nonneg hb,max_eq_left hl] at he
  rw [hv,Slice.ball_volume hm hp.le,Slice.ball_volume hm hb,← mul_sub]
  have h : radius^m - b^m ≤ ‖y‖*m*radius^(m-1) :=
    he.trans (by gcongr)
  exact (mul_le_mul_of_nonneg_left h (vol_nonneg _)).trans_eq (by ring)

theorem layer_zero (z y : E m) (hz : z ∉ rim y) : layer z y = 0 := by
  by_cases h : radius < ‖z‖ + ‖y‖
  · have hz' : radius ≤ ‖z‖ := by
      by_contra! hn
      apply hz
      refine ⟨mem_ball_zero_iff.mpr hn,?_⟩
      rw [mem_ball_zero_iff]
      exact not_lt.mpr (max_le (norm_nonneg _) (by linarith))
    have he : 1 ≤ 2*π*‖z‖ := by
      unfold radius at hz'
      rw [mul_comm]
      exact (inv_le_iff_one_le_mul₀ (by positivity : 0 < 2*π)).mp hz'
    rw [layer,ite_eq_left h,f,kin,max_eq_right (by nlinarith),sqrt_zero]
  exact ite_eq_right h

theorem layer_height (z y : E m) : layer z y ≤ √(4*π*‖y‖) := by
  unfold layer
  split
  next h =>
    have ht : 1 < 2*π*(‖z‖+‖y‖) := by
      unfold radius at h
      rw [mul_comm]
      exact (inv_lt_iff_one_lt_mul₀ (by positivity : 0 < 2*π)).mp h
    unfold f kin
    apply sqrt_le_sqrt
    exact max_le (by nlinarith only [ht,sq_nonneg (1-2*π*‖z‖)]) (by positivity)
  exact sqrt_nonneg _

theorem layer_integrable (y : E m) : Integrable (fun z => layer z y) :=
  (phase_integral m).1.mono_nonneg
    ((layer_meas m).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    (Eventually.of_forall fun _ => (layer_bound _ _).1)
    (Eventually.of_forall fun _ => (layer_bound _ _).2)

theorem window_bound (y : E m) : 0 ≤ lossWindow y ∧ lossWindow y ≤ π*weyl (m+1) :=
  ⟨integral_nonneg fun _ => (layer_bound _ _).1,
    (integral_mono (layer_integrable y) (phase_integral m).1
      fun _ => (layer_bound _ _).2).trans_eq (phase_integral m).2⟩

/-- The displacement of size t costs O(t sqrt t). Its support has volume
O(t), and the multiplier on this layer is at most O(sqrt t). -/
theorem window_small (hm : 1 ≤ m) (y : E m) :
    lossWindow y ≤ shellPrice m * (‖y‖*√‖y‖) := by
  have h₁ : MeasurableSet (rim y) := measurableSet_ball.diff measurableSet_ball
  have h₂ : volume (rim y) ≠ ⊤ := measure_ne_top_of_subset sdiff_subset measure_ball_lt_top.ne
  have h := integral_mono (layer_integrable y)
    ((integrableOn_const h₂ (C := √(4*π*‖y‖))).integrable_indicator h₁) (fun z => by
      by_cases hz : z ∈ rim y
      · rw [indicator_of_mem hz]
        exact layer_height z y
      rw [indicator_of_notMem hz,layer_zero z y hz])
  rw [integral_indicator h₁,setIntegral_const,smul_eq_mul] at h
  refine h.trans ((mul_le_mul_of_nonneg_right (rim_volume hm y) (sqrt_nonneg _)).trans_eq ?_)
  rw [sqrt_mul (by positivity)]
  unfold shellPrice
  ring

end DrumProof.Grid.Frequency
