-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.FlatGeometry
public import DrumProof.Translations
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

namespace Rough
variable {m : ℕ} {S D K T : Set (E m)} {w c t θ H ρ s γ : ℝ}

open scoped symmDiff

def majority (F : Set (E m)) (s : ℝ) :=
  {x : E m | vol (ball (0 : E m) s)/2 < vol (ball x s ∩ F)}

def regular (F : Set (E m)) (R a : ℝ) (x : E m) :=
  ∃ v : E m, ‖v‖ = 1 ∧ vol (ball x R ∩ (F ∆ halfspace x v)) < a

end Rough

end DrumProof.Grid.Frequency
