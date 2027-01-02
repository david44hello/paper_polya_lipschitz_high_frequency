-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.BVNormal
public import DrumProof.BVDual
public import DrumProof.BVJohn
public import DrumProof.BVFrontier
public import DrumProof.FreeShape
public import DrumProof.FreeStretch
public import DrumProof.BoxStack
public import DrumProof.BoxStretch
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Whole
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

open Grid Grid.Frequency LongSlab
variable {d : ℕ}

/-- The convex conclusions with Cauchy projection and boundary
coarea, John's outer bound, the line and planar spectral counts
and the Frank–Larson estimates. -/
theorem convex (hd : 3 ≤ d) (hjo : JohnOuter d)
    (hdc : DistanceCoarea d) (hmon : SurfaceMono d)
    (hm : SurfaceMono (d-1)) (hc : ParallelCoarea (d-1))
    (hi : InballArea (d-1)) (hi' : InballArea d) (hp : BoundaryCoarea d)
    (hf : FrankLarsonHalf (d-1)) (hl : CollapseLimit d)
    (hh : HigherOrder) (hw : Slice.TangWang) (hint : Slice.LineBound) :
    Eccentric d ∧ UniformSurface d := by
  have h₉ := (surface_theorems hd hdc hmon hm hc hi hi' (projection_formulas hp) hf hint).2
  have ha := aspect_errors hd hint (john_sizes (by omega) hjo) hl hw hh
  exact ⟨FreeShape.theorem_1_1 hd hjo
    (inner_layer_bound (by omega) hdc hmon) h₉ ha,h₉⟩

theorem rank (hjo : JohnOuter 3) (hex : JohnExistence 3)
    (hdc : DistanceCoarea 3) (hmon : SurfaceMono 3)
    (hm : SurfaceMono 2) (hc : ParallelCoarea 2)
    (hi : InballArea 2) (hi' : InballArea 3) (hp : BoundaryCoarea 3)
    (hf : FrankLarsonHalf 2) (hl : CollapseLimit 3)
    (hh : HigherOrder) (hw : Slice.TangWang) (hint : Slice.LineBound) :
    HighVolume 3 ∧ HighRank3 ∧ LongThree := by
  obtain ⟨h₁,h₉⟩ := convex (by decide) hjo hdc hmon hm hc hi hi' hp hf hl hh hw hint
  obtain ⟨hv,hr⟩ := high_rank_three_of_coarea h₁ h₉ hex hdc hmon
  exact ⟨hv,hr,long_three h₁ hex⟩

theorem stack_bounds (hd : 2 ≤ d)
    (hm : SurfaceMono (d-1)) (hc : ParallelCoarea (d-1)) (ha : InballArea (d-1))
    (hi : Slice.LineBound) (hw : Slice.TangWang) :
    UniformStacks d ∧ StackSaving d :=
  stack_results hd (directional_from_intervals hd hi).1 (Cone.bounded_motion hd hm hc ha)
    (FreeStretch.stable_three fun _ _ _ _ h => stable_stack hw h)

theorem stretch_planar (hi : Slice.LineBound) (hh : UniformAxes 2) :
    AnisotropicPlane :=
  FreeStretch.stable_planar hh fun _ hU hf => stable_plane hi hU hf

theorem boxes (h : UniformStacks d) (h' : StackSaving d) : BoxSaving d := by
  intro R v hR hv
  let s := 2*R
  have hs : 0 < s := by unfold s; positivity
  obtain ⟨c,K,hc,hK,hest⟩ := h 2 ((s⁻¹)^d*v) (by norm_num) (by positivity)
  refine ⟨c*s^(d-1),K/s,by positivity,by positivity,?_⟩
  intro U hu hv' z hz e he hf
  obtain ⟨p,hp,hvol⟩ := box_stack hu he hs (by simpa [s] using hz) hf
  let W := translateSet (dilateSet s⁻¹ U) p
  have hw : (s⁻¹)^d*v ≤ vol W :=
    (mul_le_mul_of_nonneg_left hv' (by positivity : 0 ≤ (s⁻¹)^d)).trans_eq hvol.symm
  refine ⟨?_,fun hd => box_all hu he hs ((h' 2 (by norm_num) W e hp).2 hd)⟩
  intro k hk
  have h₁ : K ≤ s*k := (div_le_iff₀' hs).mp hk
  have ht := hest W e hp hw 1 le_rfl (s*k) h₁
  have ha := axial_nonneg hp.1.2.2 e (show 0 ≤ 1/(s*k*1) by have := hK.trans_le h₁; positivity)
  have heq := box_deficit hu he hs zero_lt_one p k
  rw [stretch_one,stretch_one] at heq
  rw [stretch_one,heq,mul_one] at ht
  rw [mul_assoc,← mul_pow]
  have hsk := hK.trans_le h₁
  exact (le_mul_of_one_le_right (by positivity)
    (le_add_of_nonneg_right (mul_nonneg hsk.le ha))).trans ht

end DrumProof.Whole
