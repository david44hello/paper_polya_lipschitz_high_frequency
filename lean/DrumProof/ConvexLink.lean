-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.AspectLimit
public import DrumProof.CompactStacks
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.LongSlab
open Set MeasureTheory Real Filter Metric Module
open Grid Grid.Frequency Barrier
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

variable {d : ℕ}

/-- Theorems 1.1, 8.1 and 9.1 with the bounded-motion argument still
explicit. The other hypotheses are the band estimate, classical geometry,
the line counting bound, and the cited spectral bounds. -/
theorem convex_from_motion (hd : 3 ≤ d) (hb : BandInput d)
    (hj : JohnInclusions d) (hjs : JohnSizes d)
    (hdc : DistanceCoarea d) (hmon : SurfaceMono d)
    (hm : SurfaceMono (d-1)) (hc : ParallelCoarea (d-1))
    (hi : InballArea (d-1)) (hi' : InballArea d) (hp : ProjectionFormulas d)
    (hf : FrankLarsonHalf (d-1)) (hl : CollapseLimit d)
    (hh : HigherOrder) (hw : Slice.TangWang) (hint : Slice.LineBound)
    (hsm : SmallMotion d) : Eccentric d ∧ FullSurface d ∧ UniformSurface d := by
  have h₈ := surface_eight hd hdc hmon hm hc hi hp hf
  have h₉ := surface_nine hd hi' h₈ hint hsm
  have ha := aspect_errors hd hint hjs hl hw hh
  exact ⟨theorem_1_1 hd hb (width_bound (by omega) hj)
    (inner_layer_bound (by omega) hdc hmon) h₉ ha,h₈,h₉⟩

/-- Theorem 11.1 and the long-body consequence, with SmallMotion in
dimension three and the background hypotheses of convex_from_motion. -/
theorem three_from_motion (hb : BandInput 3)
    (hj : JohnInclusions 3) (hjs : JohnSizes 3) (hex : JohnExistence 3)
    (hdc : DistanceCoarea 3) (hmon : SurfaceMono 3)
    (hm : SurfaceMono 2) (hc : ParallelCoarea 2)
    (hi : InballArea 2) (hi' : InballArea 3) (hp : ProjectionFormulas 3)
    (hf : FrankLarsonHalf 2) (hl : CollapseLimit 3)
    (hh : HigherOrder) (hw : Slice.TangWang) (hint : Slice.LineBound)
    (hsm : SmallMotion 3) : HighVolume 3 ∧ HighRank3 ∧ LongThree := by
  obtain ⟨h₁,_,h₉⟩ := convex_from_motion (by decide) hb hj hjs hdc hmon hm hc hi hi' hp
    hf hl hh hw hint hsm
  obtain ⟨hv,hr⟩ := high_rank_three_of_coarea h₁ h₉ hex hdc hmon
  exact ⟨hv,hr,long_three h₁ hex⟩

end DrumProof.LongSlab
