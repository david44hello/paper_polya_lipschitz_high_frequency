-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.SurfaceEight
public import DrumProof.Gaps
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.LongSlab
open Set MeasureTheory Real Filter Metric Module
open Grid Grid.Frequency Barrier
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

variable {d m : ℕ}

/-- The inradius is bounded above by C times the shortest semiaxis,
and the second longest semiaxis by C times the diameter. -/
def JohnSizes (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ U : Set (E d), Body U →
    ∀ x T, MaxEllipsoid U x T →
      inradius U ≤ C*T.toLinearMap.singularValues (d-1) ∧
      T.toLinearMap.singularValues 1 ≤ C*diam U

end DrumProof.LongSlab
