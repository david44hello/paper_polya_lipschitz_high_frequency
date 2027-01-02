-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.RoughCore
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency.Rough
open Set MeasureTheory Filter Metric
open scoped ENNReal symmDiff Topology

set_option autoImplicit false

variable {m : ℕ} {F : Set (E m)} {s : ℝ}

/-- Intersecting with a fixed slice can only decrease the symmetric
difference of two translated balls. -/
private theorem continuous_ball_inter (ho : IsOpen F) (hf : volume F ≠ ⊤) (hs : 0 < s) :
    Continuous (fun x => vol (ball x s ∩ F)) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have hb : Drum (ball x s) := ⟨isOpen_ball,nonempty_ball.mpr hs,measure_ball_lt_top.ne⟩
  have hc : Continuous (fun y => change (ball x s) (y-x)) :=
    (change_continuous hb.1 hb.2.2).comp (continuous_id.sub continuous_const)
  have hz : Tendsto (fun y => change (ball x s) (y-x)) (𝓝 x) (𝓝 0) := by
    simpa [show change (ball x s) 0 = 0 by simp [change,shift,vol]] using hc.tendsto x
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun y => ?_) hz
  have hshift : shift (ball x s) (y-x) = ball y s := by
    ext z
    rw [shift_preimage,mem_preimage,mem_ball,mem_ball,dist_eq_norm,dist_eq_norm]
    rw [show z + -(y-x) - x = z-y by abel]
  have hm (p : E m) := (measurableSet_ball (x := p) (ε := s)).inter ho.measurableSet
  have hfin (p : E m) : volume (ball p s ∩ F) ≠ ⊤ :=
    measure_ne_top_of_subset inter_subset_right hf
  rw [Real.norm_eq_abs,abs_sub_comm,change,hshift]
  refine (abs_measureReal_sub_le_measureReal_symmDiff' (hm x).nullMeasurableSet
    (hm y).nullMeasurableSet (hfin x) (hfin y)).trans ?_
  rw [← inter_symmDiff_distrib_right]
  exact measureReal_mono inter_subset_left (measure_symmDiff_ne_top hb.2.2 measure_ball_lt_top.ne)

/-- Centers at which the slice fills strictly more than half the ball form an open set. -/
theorem majority_open (ho : IsOpen F) (hf : volume F ≠ ⊤) {s : ℝ} (hs : 0 < s) :
    IsOpen (majority F s) :=
  isOpen_lt continuous_const (continuous_ball_inter ho hf hs)

/-- At a frontier center the slice and its complement each fill half the ball. -/
theorem mixed (ho : IsOpen F) (hf : volume F ≠ ⊤) {s : ℝ} (hs : 0 < s)
    {x : E m} (hx : x ∈ frontier (majority F s)) :
    vol (ball (0 : E m) s)/2 ≤ min (vol (ball x s ∩ F)) (vol (ball x s \ F)) := by
  have he : vol (ball (0 : E m) s)/2 = vol (ball x s ∩ F) :=
    frontier_lt_subset_eq continuous_const (continuous_ball_inter ho hf hs) hx
  have hsum : vol (ball x s ∩ F) + vol (ball x s \ F) = vol (ball (0 : E m) s) :=
    (measureReal_inter_add_sdiff ho.measurableSet measure_ball_lt_top.ne).trans
      (Measure.addHaar_real_ball_center volume x s)
  exact le_min he.le (by linarith only [he,hsum])

end DrumProof.Grid.Frequency.Rough
