-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.RowFamily
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open MeasureTheory

set_option autoImplicit false

/-- Exchange the scalar with coordinate zero, leaving the tail fixed. -/
def switchAxes (n : ℕ) : ℝ × E (n+1) → ℝ × E (n+1) :=
  fun v => (v.2 0, (firstFrame n).point (v.1, WithLp.toLp 2 (fun i : Fin n => v.2 i.succ)))

theorem switch_point (n : ℕ) (x y : ℝ) (z : E n) :
    switchAxes n (y, (firstFrame n).point (x,z)) = (x, (firstFrame n).point (y,z)) := by
  have htail : WithLp.toLp 2 (fun i : Fin n => (firstFrame n).point (x,z) i.succ) = z := by
    ext i
    exact firstFrame_point_succ x z i
  exact Prod.ext (firstFrame_point_zero x z)
    (congrArg (fun w : E n => (firstFrame n).point (y,w)) htail)

theorem switch_measure (n : ℕ) : MeasurePreserving (switchAxes n) volume volume := by
  have hp : MeasurePreserving (fun p : (ℝ × ℝ) × E n =>
      (p.1.1, (firstFrame n).point (p.1.2,p.2))) volume volume :=
    ((MeasurePreserving.id (volume : Measure ℝ)).prod
      ((firstFrame n).measure_preserving (firstAxis_norm n))).comp
        (measurePreserving_prodAssoc volume volume (volume : Measure (E n)))
  have hs : MeasurePreserving (fun p : (ℝ × ℝ) × E n => (p.1.swap,p.2)) volume volume :=
    (Measure.measurePreserving_swap (μ := volume) (ν := volume)).prod
      (MeasurePreserving.id (volume : Measure (E n)))
  refine hp.of_semiconj hs ?_ ?_
  · intro p
    exact (switch_point n p.1.2 p.1.1 p.2).symm
  · apply Continuous.measurable
    exact ((PiLp.continuous_apply 2 _ 0).comp continuous_snd).prodMk
      ((firstFrame n).continuous_point.comp (continuous_fst.prodMk
        ((PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp
          (continuous_pi fun i => (PiLp.continuous_apply 2 _ i.succ).comp continuous_snd))))

theorem switch_shift (n : ℕ) (i : Fin n) (H : ℝ) (v : ℝ × E (n+1)) :
    switchAxes n (v - (0, H • EuclideanSpace.single i.succ 1)) =
      switchAxes n v - (0, H • EuclideanSpace.single i.succ 1) := by
  ext j
  · simp [switchAxes]
  · cases j using Fin.cases <;>
      simp [switchAxes, Frame.point, firstFrame, firstAxis, firstTrans]

end DrumProof.Grid.Frequency
