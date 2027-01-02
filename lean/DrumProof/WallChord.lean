-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.WallInterval
public import DrumProof.BandForm
public import DrumProof.SliceAction
public import DrumProof.SectionErrors
public import DrumProof.ChordNodes
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

open Phase Phase.Channel

set_option autoImplicit false

variable {d : ℕ} {e : E d} {F : Set (E d)} {u : E d → ℝ} {R l s : ℝ}
    {S : Set (E (d-1))} {V : Type} [AddCommGroup V] [Module ℝ V]

/-- Physical action density along the chord between the two traces of u. -/
def wallChordDensity (f : Frame e) (γ b : ℝ) (ν : Measure (E (d-1))) (J M : ℝ)
    (μ : Measure (E (d-1))) (u : E d → ℝ) (l s t : ℝ) :=
  let v := pathValue f u l s t
  let w := pathSlope f u l s
  energy v + mass w - mass v - γ * (multiplier (bandWeight J) w + multiplier high v) +
    wallPenalty b ν v - M * lowSquare μ v

private theorem wallChordDensity_eq (f : Frame e) (he : ‖e‖ = 1) (hf : F ⊆ ball 0 R)
    (hu : u ∈ testFunctions F) {hS : MeasurableSet S} (hfin : volume S ≠ ⊤)
    (γ b : ℝ) (ν : Measure (E (d-1))) (J M : ℝ) (μ : Measure (E (d-1)))
    (x y : sectionSpace hS) (hx : sectionFn f u l =ᵐ[volume] x.val)
    (hy : sectionFn f u s =ᵐ[volume] y.val) (t : ℝ) :
    wallChordDensity f γ b ν J M μ u l s t =
      ‖slopeVec l s x y‖^2 -
      ⟪(γ • bandOp J hS) (slopeVec l s x y),slopeVec l s x y⟫_ℝ -
      wallForm γ b ν (interpolate l s t x y) -
      M * lowSquare μ (interpolate l s t x y).val := by
  have hv : pathValue f u l s t =ᵐ[volume] (interpolate l s t x y).val := by
    let a := (s-t)/(s-l)
    let c := (t-l)/(s-l)
    have ha := (hx.const_smul a).trans (Lp.coeFn_smul a x.val).symm
    have hc := (hy.const_smul c).trans (Lp.coeFn_smul c y.val).symm
    exact (ha.add hc).trans (Lp.coeFn_add (a • x.val) (c • y.val)).symm
  have hw : pathSlope f u l s =ᵐ[volume] (slopeVec l s x y).val := by
    have h := (hy.sub hx).trans (Lp.coeFn_sub y.val x.val).symm
    exact (h.const_smul (s-l)⁻¹).trans (Lp.coeFn_smul (s-l)⁻¹ (y.val - x.val)).symm
  have hm : ‖slopeVec l s x y‖^2 = mass (pathSlope f u l s) :=
    Mask.PhysicalSlice.rep_mass hw
  have hp : wallForm γ b ν (interpolate l s t x y) =
      mass (pathValue f u l s t) - energy (pathValue f u l s t) +
      γ * multiplier high (pathValue f u l s t) - wallPenalty b ν (pathValue f u l s t) := by
    unfold wallForm wallPenalty
    rw [← multiplier_congr hv,← multiplier_congr hv,← portion_congr hv,
      ← form_eq (path_support f he hf hu l s t).1]
    ring
  dsimp only [wallChordDensity]
  rw [hm,LinearMap.smul_apply,real_inner_smul_left,
    band_physical J hS (section_integrable hS hfin (slopeVec l s x y)),
    ← multiplier_congr hw,hp]
  unfold lowSquare
  rw [← low_congr hv]
  ring

/-- Only the two traces at z need to agree with the physical sections. -/
theorem wall_chord_integral (f : Frame e) (he : ‖e‖ = 1) (hf : F ⊆ ball 0 R)
    (hu : u ∈ testFunctions F) (hS : MeasurableSet S) (hfin : volume S ≠ ⊤)
    (γ b : ℝ) (ν : Measure (E (d-1))) [IsFiniteMeasure ν] (J M : ℝ)
    (μ : Measure (E (d-1))) [IsFiniteMeasure μ] (hl : l < s)
    (x y : V →ₗ[ℝ] sectionSpace hS) (hx : ∀ z, x z ∈ core hS) (hy : ∀ z, y z ∈ core hS)
    (z : V) (hL : sectionFn f u l =ᵐ[volume] (x z).val)
    (hR : sectionFn f u s =ᵐ[volume] (y z).val) :
    wallAction γ b ν J M μ (s-l) x y z =
      ∫ t in Ioc l s, wallChordDensity f γ b ν J M μ u l s t := by
  rw [← wall_integral hS hfin γ b ν J M μ hl x y hx hy z]
  exact integral_congr_ae (Eventually.of_forall fun t =>
    (wallChordDensity_eq f he hf hu hfin γ b ν J M μ (x z) (y z) hL hR t).symm)

/-- Realize both endpoints in the core of the supporting ball, independently
of the section used for the wall action. -/
theorem wallChordDensity_continuous (f : Frame e) (he : ‖e‖ = 1) (hf : F ⊆ ball 0 R)
    (hu : u ∈ testFunctions F) (γ b : ℝ) (ν : Measure (E (d-1))) [IsFiniteMeasure ν]
    (J M : ℝ) (μ : Measure (E (d-1))) [IsFiniteMeasure μ] (l s : ℝ) :
    Continuous (wallChordDensity f γ b ν J M μ u l s) := by
  have hB : MeasurableSet (ball (0 : E (d-1)) R) := measurableSet_ball
  have hfin : volume (ball (0 : E (d-1)) R) ≠ ⊤ := measure_ball_lt_top.ne
  obtain ⟨x,hx,hL⟩ := section_test hB (slice_support f he hf hu l)
  obtain ⟨y,hy,hR⟩ := section_test hB (slice_support f he hf hu s)
  rw [funext (wallChordDensity_eq f he hf hu hfin γ b ν J M μ x y hL hR)]
  have hlow : QuadraticOn (fun v : core hB => lowSquare μ v.val.val) := by
    simp_rw [lowSquare,low_portion]
    have ha : MeasurableSet (ball (0 : E (d-1)) 1) := measurableSet_ball
    exact integral_quad (ν := μ) (portionMap hB hfin ha)
      (fun v : core hB => wall_portion_mem v.property ha μ)
  have hw := integrated_action_continuous (wall_quad hB hfin γ b ν) l s ⟨x,hx⟩ ⟨y,hy⟩
  have hp := integrated_action_continuous hlow l s ⟨x,hx⟩ ⟨y,hy⟩
  exact (continuous_const.sub hw).sub (continuous_const.mul hp)

theorem wallChordDensity_integrable (f : Frame e) (he : ‖e‖ = 1) (hf : F ⊆ ball 0 R)
    (hu : u ∈ testFunctions F) (γ b : ℝ) (ν : Measure (E (d-1))) [IsFiniteMeasure ν]
    (J M : ℝ) (μ : Measure (E (d-1))) [IsFiniteMeasure μ] (l s : ℝ) :
    IntegrableOn (wallChordDensity f γ b ν J M μ u l s) (Ioc l s) :=
  (wallChordDensity_continuous f he hf hu γ b ν J M μ l s).integrableOn_Icc.mono_set
    Ioc_subset_Icc_self

end DrumProof.Grid.Frequency
