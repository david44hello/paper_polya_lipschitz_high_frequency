-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.BoundaryParameters
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

namespace Flat

variable {m : ℕ}

/-- A supporting half-space with boundary passing close to x. The
point p is allowed to be any exterior point with the indicated support. -/
def Near (S : Set (E m)) (x : E m) (H : ℝ) (v : E m) : Prop :=
  ‖v‖ = 1 ∧ ∃ p, dist p x < H ∧ ∀ z ∈ S, ⟪z-p,v⟫_ℝ ≤ 0

def Cross (S : Set (E m)) (H η : ℝ) (x : E m) : Prop :=
  ∃ v w, Near S x H v ∧ Near S x H w ∧ η ≤ dist v w ∧ η ≤ dist v (-w)

def Zone (S : Set (E m)) (H : ℝ) (x : E m) : Prop :=
  ∃ z ∈ S, dist z x < H

def cap (S : Set (E m)) (H a : ℝ) (v : E m) : Set (E m) :=
  {x | Zone S H x ∧ ∃ u, Near S x H u ∧ dist u v < a}

def Strip (S : Set (E m)) (H ρ : ℝ) (x : E m) : Prop :=
  ∃ (v : E m) (l u : ℝ), ‖v‖ = 1 ∧ l ≤ u ∧
    ∀ z ∈ ball x H, (z ∈ S → ⟪z-x,v⟫_ℝ ∈ Icc l u) ∧
      (z ∉ S → ⟪z-x,v⟫_ℝ ≤ l+ρ ∨ u-ρ ≤ ⟪z-x,v⟫_ℝ)

def Plane (S : Set (E m)) (H ρ : ℝ) (x : E m) : Prop :=
  ∃ (v : E m) (u : ℝ), ‖v‖ = 1 ∧
    ∀ z ∈ ball x H, (z ∈ S → ⟪z-x,v⟫_ℝ ≤ u) ∧ (z ∉ S → u-ρ ≤ ⟪z-x,v⟫_ℝ)

end Flat

end DrumProof.Grid.Frequency
