-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.Width
public import DrumProof.Gaps
public import DrumProof.MaskBalance
public import DrumProof.StackVariation
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology

/-!
Conditional deductions for the main statements. The packet, grid, aspect and slab estimates,
local potential comparison and bounded-frequency stretching argument are internal to the paper.
The input list is not a list of previously established results.
-/

variable {d : ℕ}

theorem convex_results (hd : 3 ≤ d) (hb : BandInput d) (hj : JohnInclusions d)
    (hco : DistanceCoarea d) (hm : SurfaceMono d) (hslab : SlabErrors d)
    (hp : CompactPackets d) (ha : AspectErrors d) :
    Eccentric d ∧ FullSurface d ∧ UniformSurface d := by
  have h₈ := theorem_8_1 hd hslab
  have h₉ := theorem_9_1 hd h₈ hp
  exact ⟨theorem_1_1 hd hb (width_bound (by omega) hj) (inner_layer_bound (by omega) hco hm) h₉ ha,h₈,h₉⟩

theorem convex_three (hb : BandInput 3) (hi : JohnInclusions 3)
    (hco : DistanceCoarea 3) (hm : SurfaceMono 3) (hslab : SlabErrors 3)
    (hp : CompactPackets 3) (ha : AspectErrors 3) (hj : JohnExistence 3) :
    HighVolume 3 ∧ HighRank3 ∧ LongThree := by
  obtain ⟨h₁,_,h₉⟩ := convex_results (by decide) hb hi hco hm hslab hp ha
  obtain ⟨hv,hr⟩ := high_rank_three_of_coarea h₁ h₉ hj hco hm
  exact ⟨hv,hr,long_three h₁ hj⟩

theorem perimeter_results (hd : 2 ≤ d) (p : Potential d)
    (hp : SeparatedPackets d FixedAxes) :
    Directional d ∧ AxisSaving d ∧ FiniteSaving d := by
  have h₁ := theorem_B1_1 hd p
  have h₈ := theorem_B8_1 hd (proved_axis_geometry (by omega)) h₁ hp
  exact ⟨h₁,h₈,finite_saving_of_axes hd h₈⟩

theorem theorem_10_1 (hd : 2 ≤ d) (p : Potential d)
    (hp : SeparatedPackets d FixedAxes) (hl : LipschitzArea d) : LipschitzSaving d :=
  lipschitz_of_finite (perimeter_results hd p hp).2.2 hl

theorem uniform_axis_result (hd : 2 ≤ d) (p : Potential d)
    (hp : SeparatedPackets d MovingAxes) : UniformAxes d :=
  uniform_axes hd (proved_axis_geometry (by omega)) (theorem_B1_1 hd p) hp

theorem stack_results (hd : 2 ≤ d) (p : Potential d)
    (hs : SmallMotion d) (hl : BoundedStretchThree) : UniformStacks d ∧ StackSaving d :=
  let h := theorem_A10_1 hd (theorem_B1_1 hd p) (stack_area d) hs
  ⟨h,theorem_A9_1 h hl⟩

theorem grid_results (hd : 2 ≤ d) (hl : Grid.LongBound d) (hs : Grid.ShortBound d) :
    Potential d ∧ Directional d := Grid.directional_from_rows hd hl hs

theorem grid_spectral_results (hd : 2 ≤ d) (hc : Grid.CoarseComparison d)
    (hm : Grid.MaskedSpeed d) : Potential d ∧ Directional d :=
  Grid.directional_of_speeds hd hc hm

/-- The planar case of Theorem B8.4 with the two substantial profile inputs explicit. -/
theorem planar_results (p : Potential 2) (hp : SeparatedPackets 2 MovingAxes)
    (hb : BandInput 2) (hm : MovingProfile) (hi : Slice.LineBound) :
    UniformAxes 2 ∧ AnisotropicPlane :=
  let h := uniform_axis_result le_rfl p hp
  ⟨h, all_planar hb h hm (Slice.planar_gap hi)⟩

theorem stack_three (p : Potential 3) (hs : SmallMotion 3)
    (hb : BandInput 3) (hf : FixedProfile 3) (ht : Slice.TangWang) :
    UniformStacks 3 ∧ StackSaving 3 :=
  stack_results (by decide) p hs (bounded_three hb hf (Slice.stack_gap ht))

end DrumProof
