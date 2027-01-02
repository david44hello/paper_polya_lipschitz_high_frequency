-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.BallConditions
public import DrumProof.LowDifference
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Mask.PhysicalSlice
open MeasureTheory Frequency

set_option autoImplicit false

variable {d : ℕ} {F : Set (E d)} {e : E d} {f : Frame e}
    {I : Index d → Set ℝ} {H α ε q r γ l s x p : ℝ}
    {V : Submodule ℝ (E d → ℝ)}
    (a : Prototype d α H γ ε q r) (w : PhysicalSlice F f I H α l s x p V)
    [NeZero (d-1)] {A : ℝ} (g : Prototype.Rates d γ A) (J : ℝ)
    (ν : Measure (E (d-1))) [IsFiniteMeasure ν]

theorem low_sample (v : sectionSpace (sectionMeas w)) :
    ‖(sample a g w J ν).u.R v‖^2 = lowSquare ν v.val :=
  output_sq (ν := ν) (u := (sample a g w J ν).u.R v)
    (Columns.sample_output (data a g w J) ν v)

theorem low_path (v : V) (t : ℝ)
    (h : pathValue f v.val l s t =ᵐ[volume] (Frequency.interpolate l s t (w.L v) (w.R v)).val) :
    ‖(sample a g w J ν).u.R (Frequency.interpolate l s t (w.L v) (w.R v))‖^2 =
      lowSquare ν (pathValue f v.val l s t) := by
  refine (low_sample a w g J ν (Frequency.interpolate l s t (w.L v) (w.R v))).trans ?_
  unfold lowSquare
  rw [low_congr h]

theorem low_path_cont (v : V) :
    Continuous (fun t : ℝ =>
      ‖(sample a g w J ν).u.R (Frequency.interpolate l s t (w.L v) (w.R v))‖^2) := by
  let R : sectionSpace (sectionMeas w) →ₗ[ℝ] Lp ℝ 2 ν := (sample a g w J ν).u.R
  change Continuous (fun t : ℝ => ‖R (Frequency.interpolate l s t (w.L v) (w.R v))‖^2)
  simp only [Frequency.interpolate, map_add, map_smul]
  exact ((((continuous_const.sub continuous_id).div_const (s-l)).smul continuous_const).add
    (((continuous_id.sub continuous_const).div_const (s-l)).smul continuous_const)).norm.pow 2

end DrumProof.Grid.Mask.PhysicalSlice
