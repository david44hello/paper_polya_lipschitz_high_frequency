-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.FlatInterior
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

namespace Flat
variable {m : ℕ} {S : Set (E m)} {x y v u : E m} {r a η H ρ L κ : ℝ}

open Boundary

/-- Control of the two physical outputs away from the exceptional set.
Every comparison has the same smooth test as input and charges the
whole energy above the transverse threshold only once. -/
def Away (P : Model m) (w c t : ℝ) : Prop :=
  ∃ H ρ : ℝ, 0 < H ∧ 0 < ρ ∧
    ∀ S D : Set (E m), ∀ ho : IsOpen S, volume S ≠ ⊤ → ∀ hd : IsOpen D,
      (∀ x, Zone S H x → x ∉ D → P S H ρ x) →
      ∀ v ∈ core ho.measurableSet,
        let x := (sectionMetric ho.measurableSet).J v
        ‖output (ho.measurableSet.compl.diff hd.measurableSet) x‖^2 +
        c*‖output ((tube_measurable S (3*w)).diff hd.measurableSet) x‖^2 ≤
        multiplier high v.val + t*wallControl (1/4) 0 v^2

def StripEstimate (m : ℕ) : Prop :=
  ∀ w : ℝ, 4 ≤ w → ∀ t : ℝ, 0 < t → Away (m := m) Strip w 0 t

def PlaneEstimate (m : ℕ) : Prop :=
  ∀ w : ℝ, 4 ≤ w → ∀ θ : ℝ, 0 < θ →
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ Away (m := m) Plane w c (θ*c)

end Flat

end DrumProof.Grid.Frequency
