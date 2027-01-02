-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.FlatReduction
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

namespace Local
open scoped symmDiff
variable {m : ℕ} {S D E₀ : Set (E m)} {x v : E m} {r R a t c w ρ : ℝ}

abbrev Operator (m : ℕ) := RealSpace m →L[ℝ] RealSpace m

def cut (x : E m) (R : ℝ) : Operator m :=
  mask (show MeasurableSet (ball x R) from measurableSet_ball)

def massOn (hS : MeasurableSet S) (u : RealSpace m) := ‖mask hS u‖^2

def cost (T : Operator m) (R : ℝ) (u : RealSpace m) (x : E m) :=
  ‖T (cut x R u) - cut x R (T u)‖^2

def Controlled (T : Operator m) : Prop :=
  ∀ t : ℝ, 0 < t → ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R → ∀ u : RealSpace m,
    Integrable (cost T R u) ∧
    (∫ x, cost T R u x) ≤ t*vol (ball (0:E m) R)*‖u‖^2

/-- The output on a ball depends only on the input in its enlargement. -/
def Range (T : Operator m) (a : ℝ) : Prop :=
  ∀ (u : RealSpace m) (x : E m) (R : ℝ), 0 < R →
    cut x R (T (cut x (R+a) u)) = cut x R (T u) ∧
    cut x (R+a) (T (cut x R u)) = T (cut x R u)

def Approximable (T : Operator m) : Prop :=
  ∀ t : ℝ, 0 < t → ∃ (A : Operator m) (a : ℝ), 0 < a ∧ Range A a ∧ ‖T-A‖ ≤ t

end Local

end DrumProof.Grid.Frequency
