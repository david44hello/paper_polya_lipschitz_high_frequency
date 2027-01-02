-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.StripSquareExact
public import DrumProof.AxialDerivative
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Filter

set_option autoImplicit false

/-- The strip mass of a smooth core representative is controlled by its left
wall trace and the energy of its first partial derivative on the same strip. -/
theorem smooth_strip_bound {n : ℕ} {D : Set (E (n+1))} {hD : MeasurableSet D}
    {s : Finset (Row n)} {H l : ℝ} {k : ℤ} {u : E (n+1) → ℝ}
    (hH : 0 < H) (hs : separatedRows s) (hk : ∀ p ∈ s, p.1 0 = k)
    (hl : 0 < l) (hl' : l ≤ 1) (x : core hD) (hu : u ∈ testFunctions D)
    (he : u =ᵐ[volume] x.val.val) :
    ‖sectionRestrict hD (rowStrip_measurable H l s) x.val‖^2 ≤
      2*l*(∫ y, u y ^ 2 ∂leftWalls H s) + 2*l^2*(∫ y in rowStrip H l s, pd 0 u y ^ 2) := by
  have hg : pd 0 u ∈ testFunctions D := along_test (firstAxis n) hu
  have hi : MemLp (pd 0 u) 2 := hg.1.continuous.memLp_of_hasCompactSupport hg.2.1
  let _ := leftWalls_finite H s
  have hw : MemLp u 2 (leftWalls H s) := hu.1.continuous.memLp_of_hasCompactSupport hu.2.1
  refine (rowStrip_restrict_sq_le hD x.val hH s l).trans ?_
  refine (strip_square_congr he H l s).symm.trans_le ?_
  rw [← strip_square_eq hH hs hk hl hl' hi]
  refine strip_extension hH hl ((memLp_congr_ae he).mpr (Lp.memLp x.val.val)) hi
    hu.1.continuous.measurable hg.1.continuous.measurable ?_ ?_ hw.integrable_sq
  · refine Eventually.of_forall fun z _ _ _ => ?_
    have hc : ContDiff ℝ 1 u := hu.1.of_le (by simp)
    have ht : ContDiff ℝ 1 (fun t : ℝ => (firstFrame n).point (t,z)) := by
      unfold Frame.point
      fun_prop
    exact (hc.comp ht).contDiffOn.absolutelyContinuousOnInterval
  exact Eventually.of_forall fun z => Eventually.of_forall fun t =>
    (along_deriv (firstFrame n) hu t z).deriv

end DrumProof.Grid.Frequency
