-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.StableConsequences
public import DrumProof.Results
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

open Grid.Frequency

variable {d : ℕ}

/-- On a set of finite perimeter the uniform high-frequency estimate
along two orthogonal directions suffices without any choice of stretch. -/
theorem finite_of_uniform (hd : 2 ≤ d) (h : UniformAxes d) : FiniteSaving d := by
  obtain ⟨c,hc,haxis⟩ := h
  obtain ⟨e,f,he,hf,hef⟩ := orthogonal_axes hd
  refine ⟨c/2,by positivity,?_⟩
  intro U hU hp
  obtain ⟨K,hK,hs⟩ := haxis U hU hp
  refine ⟨K,hK,?_⟩
  intro k hk
  have hk' := hK.trans_le hk
  have hbound := mul_le_mul_of_nonneg_left (perimeter_le_two_cross hp he hef)
    (show 0 ≤ c * k^(d-1) by positivity)
  have hsum := add_le_add ((hs e he).original hU.2.2 hc hk' hk)
    ((hs f hf).original hU.2.2 hc hk' hk)
  linarith only [hbound,hsum]

/-- The B8 packet estimate uniform over axes would simultaneously
give A4.1 and, with the Lipschitz perimeter identification, Theorem 10.1. -/
theorem perimeter_of_moving (hd : 2 ≤ d) (hi : Slice.LineBound)
    (hp : SeparatedPackets d MovingAxes) :
    UniformAxes d ∧ FiniteSaving d ∧ (LipschitzArea d → LipschitzSaving d) := by
  have h := uniform_axes hd (proved_axis_geometry (by omega))
    (directional_from_intervals hd hi).2 hp
  have h' := finite_of_uniform hd h
  exact ⟨h,h',lipschitz_of_finite h'⟩

theorem stretch_B8_4 (hi : Slice.LineBound) (hb : BandInput 2)
    (hp : ∀ d : ℕ, 2 ≤ d → SeparatedPackets d MovingAxes) :
    (∀ d : ℕ, 2 ≤ d → UniformAxes d) ∧ AnisotropicPlane := by
  have h (d) hd := (perimeter_of_moving hd hi (hp d hd)).1
  exact ⟨h,planar_from_axes hb hi (h 2 le_rfl)⟩

/-- A9.1 and A10.1 reduced to the estimate for bounded axial motion. -/
theorem stretch_stacks (hd : 2 ≤ d) (hi : Slice.LineBound)
    (hb : BandInput 3) (hw : Slice.TangWang) (hs : SmallMotion d) :
    UniformStacks d ∧ StackSaving d :=
  stack_results hd (directional_from_intervals hd hi).1 hs (bounded_stack hb hw)

end DrumProof
