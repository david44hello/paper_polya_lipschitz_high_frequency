-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.LongConvex
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.LongSlab
open Set MeasureTheory Real Filter Metric Module
open Grid Grid.Frequency Barrier
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

variable {m d : ℕ}

theorem distance_of_parallel (hm : 1 ≤ m) (h : ParallelCoarea m) :
    DistanceCoarea m := by
  let _ : NeZero m := ⟨by omega⟩
  intro U hU
  have he : innerLayer U (inradius U) = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    rintro x ⟨r,hr,hb⟩
    apply hr.not_ge
    refine le_csSup ?_ ⟨(hU.inradius_pos hm).le.trans hr.le,x,hb⟩
    refine ⟨diam U,?_⟩
    rintro s ⟨hs,y,hys⟩
    have hle := diam_mono hys hU.2.2.1
    rw [diam_ball_eq y hs] at hle
    linarith only [hs,hle]
  have hh := (h _ hU _ (hU.inradius_pos hm)).2
  rwa [he,show vol (∅ : Set (E m)) = 0 by simp [vol],sub_zero] at hh

/-- Section 8 slab bound obtained from the half-order Riesz estimate
and the classical coarea, projection and convex area formulas. -/
theorem long_errors (hd : 3 ≤ d)
    (hdc : DistanceCoarea d) (hmon : SurfaceMono d)
    (hm : SurfaceMono (d-1)) (hc : ParallelCoarea (d-1))
    (hi : InballArea (d-1)) (hp : ProjectionFormulas d) (hf : FrankLarsonHalf (d-1)) :
    SlabErrors d := by
  have hs := inner_layer_bound (by omega : 1 ≤ d-1) (distance_of_parallel (by omega) hc) hm
  exact slab_errors hd (unit_long hd (inner_layer_bound (by omega) hdc hmon)
    hs hm hc hi hp hf)

/-- Theorem 8.1, uniform in the two diverging parameters with no
condition on their relative size. -/
theorem surface_eight (hd : 3 ≤ d)
    (hdc : DistanceCoarea d) (hmon : SurfaceMono d)
    (hm : SurfaceMono (d-1)) (hc : ParallelCoarea (d-1))
    (hi : InballArea (d-1)) (hp : ProjectionFormulas d) (hf : FrankLarsonHalf (d-1)) :
    FullSurface d :=
  theorem_8_1 hd (long_errors hd hdc hmon hm hc hi hp hf)

end DrumProof.LongSlab
