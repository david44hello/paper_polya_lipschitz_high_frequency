-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.UniformChord
public import DrumProof.SampleRate
public import DrumProof.RepairedCut
public import DrumProof.ChannelCountBound
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Mask.PhysicalSlice
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

open Phase Phase.Channel Frequency ProjectionLoss

variable {d : ℕ} [NeZero (d-1)] {F Z : Set (E d)} {e : E d} {f : Frame e}
    {I : Index d → Set ℝ} {H α ε q r γ l s x p M A ρ : ℝ}
    {V : Submodule ℝ (E d → ℝ)}
    (a : Prototype d α H γ ε q r) (g : Prototype.Rates d γ A)
    (w : PhysicalSlice F f I H α l s x p V) (J : ℝ)

variable {U : Submodule ℝ (sectionSpace (sectionMeas w))}

def leftIn (h : w.nodes ≤ U) : V →ₗ[ℝ] U :=
  w.L.codRestrict U fun v => h (w.left (LinearMap.mem_range_self w.L v))

def rightIn (h : w.nodes ≤ U) : V →ₗ[ℝ] U :=
  w.R.codRestrict U fun v => h (w.right (LinearMap.mem_range_self w.R v))

def traceAt [FiniteDimensional ℝ U] (ρ : ℝ) (z : U) :=
  ⟪repaired U ((physical a w).metric ε) ρ z,z⟫_ℝ

variable (ν : Measure (E (d-1))) [IsFiniteMeasure ν]
    (b : (sample a g w J ν).u.Enlargement (sample a g w J ν).nodes (3*M) γ ρ)

theorem lifted_density (z : V) (t : ℝ) :
    b.data.kineticForm γ (slopeVec l s (w.leftIn b.contains z) (w.rightIn b.contains z)) -
    b.data.potentialForm (Frequency.interpolate l s t (w.leftIn b.contains z)
      (w.rightIn b.contains z)) =
    chordBase a w J z t - 3*M * lowSquare ν (pathValue f z.val l s t) := by
  rw [← low_path a w g J ν z t (w.chord_ae z t)]
  change inertial a w J (w.velocity z) -
    ((physical a w).adjusted ε (sectionForm γ (penaltySet a w)) (w.nodePoint z t).val +
    3*M * ‖(sample a g w J ν).u.R (w.chord z t)‖^2) =
      chordBase a w J z t - 3*M * ‖(sample a g w J ν).u.R (w.chord z t)‖^2
  unfold chordBase baseAction elastic
  ring

end DrumProof.Grid.Mask.PhysicalSlice
