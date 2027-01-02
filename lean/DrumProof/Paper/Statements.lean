-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.WholeResults
public import DrumProof.LineSample
public import DrumProof.InballLayers
import Mathlib.Tactic

@[expose] public noncomputable section
set_option autoImplicit false

namespace DrumProof.Paper
open MeasureTheory Set Filter
open Grid.Frequency Grid.Frequency.Geom LongSlab
open scoped InnerProductSpace ENNReal Topology

/-- Theorem 1.1. In d ≥ 3, for any bounded nonempty open convex set, any maximum-volume ellipsoid in its
closure and any k > 0 in one of the three regimes of Eccentric, the deficit has the stated
dimensional lower bound. Given John's outer containment, distance and parallel coarea,
surface monotonicity, boundary coarea and projection, the half-order and higher-order Riesz
bounds, collapse and the planar count. -/
theorem eccentric {d : ℕ} (hd : 3 ≤ d) (hjo : JohnOuter d)
    (hdc : DistanceCoarea d) (hmon : SurfaceMono d)
    (hm : SurfaceMono (d-1)) (hc : ParallelCoarea (d-1))
    (hp : BoundaryCoarea d)
    (hf : FrankLarsonHalf (d-1)) (hl : CollapseLimit d)
    (hh : HigherOrder) (hw : Slice.TangWang) :
    Eccentric d :=
  (Whole.convex hd hjo hdc hmon hm hc
    (inball_from_parallel (by omega) hm hc) (inball_from_layers (by omega) hmon hdc)
    hp hf hl hh hw Slice.grid_bound).1

/-- Theorem 8.1. For bounded nonempty open convex sets in d ≥ 3 and each positive error, a single threshold
on both diameter divided by inradius and frequency times inradius gives the one-sided
surface coefficient. Given distance and parallel coarea, surface monotonicity, boundary
coarea and projection and the half-order Riesz bound. -/
theorem surface_asymptotic {d : ℕ} (hd : 3 ≤ d)
    (hdc : DistanceCoarea d) (hmon : SurfaceMono d)
    (hm : SurfaceMono (d-1)) (hc : ParallelCoarea (d-1))
    (hp : BoundaryCoarea d)
    (hf : FrankLarsonHalf (d-1)) :
    FullSurface d :=
  surface_eight hd hdc hmon hm hc
    (inball_from_parallel (by omega) hm hc) (projection_formulas hp) hf

/-- Theorem 9.1. For bounded nonempty open convex sets in d ≥ 3, the surface saving is uniform once
frequency times inradius reaches a dimensional threshold. Given distance and parallel
coarea, surface monotonicity, boundary coarea and projection and the half-order Riesz
bound. -/
theorem surface_uniform {d : ℕ} (hd : 3 ≤ d)
    (hdc : DistanceCoarea d) (hmon : SurfaceMono d)
    (hm : SurfaceMono (d-1)) (hc : ParallelCoarea (d-1))
    (hp : BoundaryCoarea d)
    (hf : FrankLarsonHalf (d-1)) :
    UniformSurface d :=
  (surface_theorems hd hdc hmon hm hc
    (inball_from_parallel (by omega) hm hc) (inball_from_layers (by omega) hmon hdc)
    (projection_formulas hp) hf Slice.grid_bound).2

/-- Theorem 10.1. For each bounded nonempty open set with one-sided Lipschitz boundary in d ≥ 2, the
high-frequency saving has a dimensional coefficient and a set-dependent threshold. Given
transverse BV slicing, sectional bounds with a positive ball constant and the Lipschitz
area identity. -/
theorem lipschitz {d : ℕ} (hd : 2 ≤ d)
    {C : ℝ} (hc : 0 < C) (hs : BV.Slicing d C) (hl : LipschitzArea d) :
    LipschitzSaving d :=
  lipschitz_of_finite (BV.finite hd Slice.grid_bound hc hs) hl

/-- Theorem 11.1. For bounded nonempty open convex sets in dimension three, the volume-frequency and strict
rank thresholds are uniform. The final clause adds all-frequency strictness for large
diameter divided by inradius from Theorem 1.1. Given existence and John's outer
containment, distance and parallel coarea, surface monotonicity, boundary coarea and
projection, the half-order and higher-order Riesz bounds, collapse and the planar
count. -/
theorem high_rank (hjo : JohnOuter 3) (hex : JohnExistence 3)
    (hdc : DistanceCoarea 3) (hmon : SurfaceMono 3)
    (hm : SurfaceMono 2) (hc : ParallelCoarea 2)
    (hp : BoundaryCoarea 3)
    (hf : FrankLarsonHalf 2) (hl : CollapseLimit 3)
    (hh : HigherOrder) (hw : Slice.TangWang) :
    HighVolume 3 ∧ HighRank3 ∧ LongThree :=
  Whole.rank hjo hex hdc hmon hm hc
    (inball_from_parallel (by decide) hm hc) (inball_from_layers (by decide) hmon hdc)
    hp hf hl hh hw Slice.grid_bound

/-- Theorem A4.1. For open sets of finite positive volume and finite perimeter in d ≥ 2, the perimeter saving
and strictness hold above a set-dependent frequency. Given transverse BV slicing and
sectional bounds with a positive ball constant. -/
theorem finite_perimeter {d : ℕ} (hd : 2 ≤ d)
    {C : ℝ} (hc : 0 < C) (hs : BV.Slicing d C) :
    FiniteSaving d ∧
      ∀ U : Set (E d), Drum U → FinitePerimeter U → ∃ K : ℝ, 0 < K ∧
        ∀ k : ℝ, K ≤ k → 0 < deficit U k := by
  have ht := BV.finite hd Slice.grid_bound hc hs
  refine ⟨ht,?_⟩
  intro U hu hper
  obtain ⟨e,_,he,_,_⟩ := orthogonal_axes hd
  have hp : 0 < perimeter U := (cross_positive hd hu he (hper.cross e)).trans_le
    (csSup_le_csSup hper ⟨0,zero_cross U e⟩ (crossFluxes_subset U e))
  obtain ⟨c,hc',h⟩ := ht
  obtain ⟨K,hK,hk⟩ := h U hu hper
  refine ⟨K,hK,?_⟩
  intro k hkk
  have hk' := hK.trans_le hkk
  exact lt_of_lt_of_le (by positivity) (hk k hkk)

/-- Theorem A9.1. For normalized stacks in d ≥ 2 the high-frequency estimate holds for all axial factors L ≥
1. In dimension three each stack has strictness at every positive frequency after
sufficient stretch along its axis. The common-ball consequence adds an original-scale bound
for bounded open stacks of volume at least a common positive constant. Given sectional
surface monotonicity, parallel coarea and the strict planar count. -/
theorem stack_bounds {d : ℕ} (hd : 2 ≤ d)
    (hm : SurfaceMono (d-1)) (hc : ParallelCoarea (d-1)) (hw : Slice.TangWang) :
    StackSaving d ∧ Whole.BoxSaving d := by
  obtain ⟨h₁,h₂⟩ := Whole.stack_bounds hd hm hc
    (inball_from_parallel (by omega) hm hc) Slice.grid_bound hw
  exact ⟨h₂,Whole.boxes h₁ h₂⟩

/-- Theorem A10.1. In d ≥ 2 the high-frequency estimate holds for all L ≥ 1 with uniform constants on
normalized stacks of bounded transverse radius and volume at least a common positive
constant. A normalized stack is nonempty and open, has heights in (0,1) and has convex or
empty sections at almost every height along its unit axis. Given sectional surface
monotonicity and parallel coarea. -/
theorem uniform_stacks {d : ℕ} (hd : 2 ≤ d)
    (hm : SurfaceMono (d-1)) (hc : ParallelCoarea (d-1)) :
    UniformStacks d :=
  theorem_A10_1 hd (directional_from_intervals hd Slice.grid_bound).2 (stack_area d) (Cone.bounded_motion hd hm hc
    (inball_from_parallel (by omega) hm hc))

/-- Theorem B1.1. For every open set of finite volume in d ≥ 2, every unit axis and every positive frequency,
the directional deficit bound holds with dimensional constants. -/
theorem directional {d : ℕ} (hd : 2 ≤ d) :
    Directional d :=
  (directional_from_intervals hd Slice.grid_bound).2

/-- Theorem B8.1. For an open set U of finite positive volume in d ≥ 2 and a fixed unit axis e of finite
transverse variation, the estimate at k ≥ K(U,e) is uniform for every axial factor L > 0.
Given transverse BV slicing and sectional bounds with a positive ball constant. -/
theorem fixed_stretch {d : ℕ} (hd : 2 ≤ d)
    {C : ℝ} (hc : 0 < C) (hs : BV.Slicing d C) :
    AxisSaving d :=
  fixed_axis hd Slice.grid_bound hc hs.facts

/-- Theorem B8.4. For each open set of finite positive volume and finite perimeter in d ≥ 2, one frequency
threshold works for every unit axis and every axial factor L > 0. Given transverse BV
slicing with a positive ball constant, sectional bounds, polar decomposition, perimeter
tangents and line variation. -/
theorem uniform_stretch {d : ℕ} (hd : 2 ≤ d)
    {C : ℝ} (hc : 0 < C) (hs : BV.Slicing d C) (hp : BV.PerimeterFacts d) :
    UniformAxes d :=
  (Geom.perimeter_results hd Slice.grid_bound hc (BV.surface (BV.duality d) hs hp)).1

/-- Theorem B8.4. For each planar open set of finite positive area and finite perimeter, every invertible
linear image has strictness at every positive frequency once its singular value ratio
reaches a set-dependent threshold. Given transverse BV slicing with a positive ball
constant, sectional bounds, polar decomposition, perimeter tangents and line
variation. -/
theorem planar_stretch {C : ℝ} (hc : 0 < C) (hs : BV.Slicing 2 C) (hp : BV.PerimeterFacts 2) :
    AnisotropicPlane :=
  Whole.stretch_planar Slice.grid_bound (Geom.perimeter_results le_rfl Slice.grid_bound hc (BV.surface (BV.duality 2) hs hp)).1

end DrumProof.Paper
