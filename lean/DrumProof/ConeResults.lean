-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.ConeProof
public import DrumProof.ConvexLink
public import DrumProof.StretchResults
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false


open Grid.Frequency LongSlab
variable {d : ℕ}

/-- Theorems A9.1 and A10.1 with geometric and spectral inputs. -/
theorem stack_theorems (hd : 2 ≤ d)
    (hm : SurfaceMono (d-1)) (hc : ParallelCoarea (d-1)) (ha : InballArea (d-1))
    (hi : Slice.LineBound) (hb : BandInput 3) (hw : Slice.TangWang) :
    UniformStacks d ∧ StackSaving d :=
  stretch_stacks hd hi hb hw (Cone.bounded_motion hd hm hc ha)

/-- The uniform surface deficit of Theorem 9.1, including the sharp
large-aspect estimate of Theorem 8.1 used in its proof. -/
theorem surface_theorems (hd : 3 ≤ d)
    (hdc : DistanceCoarea d) (hmon : SurfaceMono d)
    (hm : SurfaceMono (d-1)) (hc : ParallelCoarea (d-1))
    (hi : InballArea (d-1)) (hi' : InballArea d) (hp : ProjectionFormulas d)
    (hf : FrankLarsonHalf (d-1)) (hint : Slice.LineBound) :
    FullSurface d ∧ UniformSurface d := by
  have h₈ := surface_eight hd hdc hmon hm hc hi hp hf
  exact ⟨h₈,surface_nine hd hi' h₈ hint (Cone.bounded_motion (by omega) hm hc hi)⟩

/-- Theorem 1.1. The collapse and Riesz estimates are named inputs.
The bounded-motion and uniform surface comparisons are internal. -/
theorem eccentric_theorem (hd : 3 ≤ d) (hb : BandInput d)
    (hj : JohnInclusions d) (hjs : JohnSizes d)
    (hdc : DistanceCoarea d) (hmon : SurfaceMono d)
    (hm : SurfaceMono (d-1)) (hc : ParallelCoarea (d-1))
    (hi : InballArea (d-1)) (hi' : InballArea d) (hp : ProjectionFormulas d)
    (hf : FrankLarsonHalf (d-1)) (hl : CollapseLimit d)
    (hh : HigherOrder) (hw : Slice.TangWang) (hint : Slice.LineBound) :
    Eccentric d :=
  (convex_from_motion hd hb hj hjs hdc hmon hm hc hi hi' hp hf hl hh hw hint
    (Cone.bounded_motion (by omega) hm hc hi)).1

/-- Theorem 11.1 and the three-dimensional long-body corollary. -/
theorem high_rank_theorem (hb : BandInput 3)
    (hj : JohnInclusions 3) (hjs : JohnSizes 3) (hex : JohnExistence 3)
    (hdc : DistanceCoarea 3) (hmon : SurfaceMono 3)
    (hm : SurfaceMono 2) (hc : ParallelCoarea 2)
    (hi : InballArea 2) (hi' : InballArea 3) (hp : ProjectionFormulas 3)
    (hf : FrankLarsonHalf 2) (hl : CollapseLimit 3)
    (hh : HigherOrder) (hw : Slice.TangWang) (hint : Slice.LineBound) :
    HighVolume 3 ∧ HighRank3 ∧ LongThree :=
  three_from_motion hb hj hjs hex hdc hmon hm hc hi hi' hp hf hl hh hw hint
    (Cone.bounded_motion (by decide) hm hc hi)

end DrumProof
