-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.WallForm
public import DrumProof.LiftPassage
public import DrumProof.LowDifference
public import DrumProof.UpperMetric
public import DrumProof.AffineIntegral
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

open Phase Phase.Channel

set_option autoImplicit false

variable {m : ℕ} {S : Set (E m)} {V : Type} [AddCommGroup V] [Module ℝ V]

def wallAction {hS : MeasurableSet S} (γ b : ℝ) (ν : Measure (E m)) (J M : ℝ)
    (μ : Measure (E m)) (h : ℝ) (x y : V →ₗ[ℝ] sectionSpace hS) (z : V) :=
  intervalAction (fun u : sectionSpace hS => ‖u‖^2 - ⟪(γ • bandOp J hS) u,u⟫_ℝ)
    (fun u : sectionSpace hS => wallForm γ b ν u + M*lowSquare μ u.val) h (x z) (y z)

/-- The same restriction realizes the low potential for every pair of traces.
Only the restriction measure needs to be finite for this identity. -/
theorem wall_potential [NeZero m] (hS : MeasurableSet S) (hf : volume S ≠ ⊤)
    (γ b : ℝ) (ν : Measure (E m)) (J M : ℝ) (μ : Measure (E m)) [IsFiniteMeasure μ] :
    ∃ (P : sectionSpace hS →ₗ[ℝ] LowSpace m) (R : sectionSpace hS →ₗ[ℝ] Lp ℝ 2 μ),
      (∀ v, ‖P v‖^2 = ⟪(sectionMetric hS).cut (sectionMetric hS).free v,v⟫_ℝ) ∧
      (∀ v, ⇑(R v) =ᵐ[μ] low v.val) ∧
      LowBand.TraceBound (core hS) P R (lowCost m * μ.real univ) ∧
      ∀ {V : Type} [AddCommGroup V] [Module ℝ V] (h : ℝ) (x y : V →ₗ[ℝ] sectionSpace hS),
        Barrier.localAction (γ • bandOp J hS) (wallForm γ b ν) M R h x y =
          wallAction γ b ν J M μ h x y := by
  obtain ⟨P,R,hP,hR,ht⟩ :=
    compressed_potential hf (sectionSpace hS).subtypeₗᵢ (section_support hS) μ
  refine ⟨P,R,hP,hR,fun n v _ => ht n v (fun _ => Submodule.mem_top),?_⟩
  have he (v : sectionSpace hS) : ‖R v‖^2 = lowSquare μ v.val :=
    output_sq (u := R v) (hR v)
  intro V _ _ h x y
  funext z
  simp_rw [Barrier.localAction,wallAction,he]

/-- On core endpoints, the wall action integrates the kinetic term at the
constant slope and both potentials along the affine segment. -/
theorem wall_integral (hS : MeasurableSet S) (hf : volume S ≠ ⊤)
    (γ b : ℝ) (ν : Measure (E m)) [IsFiniteMeasure ν] (J M : ℝ)
    (μ : Measure (E m)) [IsFiniteMeasure μ] {l s : ℝ} (hl : l < s)
    (x y : V →ₗ[ℝ] sectionSpace hS) (hx : ∀ z, x z ∈ core hS) (hy : ∀ z, y z ∈ core hS)
    (z : V) :
    (∫ t in Ioc l s, ‖slopeVec l s (x z) (y z)‖^2 -
      ⟪(γ • bandOp J hS) (slopeVec l s (x z) (y z)),slopeVec l s (x z) (y z)⟫_ℝ -
      wallForm γ b ν (interpolate l s t (x z) (y z)) -
      M * lowSquare μ (interpolate l s t (x z) (y z)).val) =
      wallAction γ b ν J M μ (s-l) x y z := by
  have hs : (γ • bandOp J hS).IsSymmetric := by
    intro u v
    rw [LinearMap.smul_apply,LinearMap.smul_apply,real_inner_smul_left,
      real_inner_smul_right,band_symm J hS u v]
  have hk := (QuadraticOn.sq_norm (X := ↥(core hS)) (H := ↥(sectionSpace hS))
    (core hS).subtype).sub
    ((QuadraticOn.operator _ hs).pull (W := ↥(core hS)) (core hS).subtype)
  have hlow : QuadraticOn (fun v : core hS => lowSquare μ v.val.val) := by
    simp_rw [lowSquare,low_portion]
    have ha : MeasurableSet (ball (0 : E m) 1) := measurableSet_ball
    exact integral_quad (ν := μ) (portionMap hS hf ha)
      (fun v : core hS => wall_portion_mem v.property ha μ)
  have hp := (wall_quad hS hf γ b ν).sub (hlow.mul M).neg
  simp only [sub_neg_eq_add] at hp
  refine Eq.trans ?_ (integral_intervalAction hk hp hl ⟨x z,hx z⟩ ⟨y z,hy z⟩)
  exact integral_congr_ae (Eventually.of_forall fun _ => sub_sub _ _ _)

end DrumProof.Grid.Frequency
