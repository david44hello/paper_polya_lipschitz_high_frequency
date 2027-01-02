-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.FormDifference
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Mask.PhysicalSlice
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

open Phase Frequency

variable {d : ℕ} {F : Set (E d)} {e : E d} {f : Frame e}
    {I : Index d → Set ℝ} {H α ε q r γ l s x p : ℝ}
    {V : Submodule ℝ (E d → ℝ)} {u : E (d-1) → ℝ}
    (a : Prototype d α H γ ε q r) (w : PhysicalSlice F f I H α l s x p V)

def elastic (v : core (sectionMeas w)) :=
  ‖v.val‖^2 - (physical a w).adjusted ε (sectionForm γ (penaltySet a w)) v.val

def inertial (J : ℝ) (v : sectionSpace (sectionMeas w)) :=
  ‖v‖^2 - ⟪(physical a w).kinetic ε γ (bandOp J (sectionMeas w)) v,v⟫_ℝ

theorem elastic_form : QuadraticOn (elastic a w) := by
  let S := core (sectionMeas w)
  have hm := QuadraticOn.sq_norm (X := ↥S) (H := ↥(sectionSpace (sectionMeas w))) S.subtype
  have hq := form_quad (sectionMeas w) w.regular.finite γ (penaltySet a w)
  have hp := QuadraticOn.sq_norm (X := ↥S) (H := EuclideanSpace ℝ (Fin w.k))
    ((physical a w).coeff.comp S.subtype)
  exact hm.sub (hq.sub (hp.mul (penalty ε)))

theorem inertial_form (J : ℝ) : QuadraticOn (inertial a w J) := by
  let P := physical a w
  have h := P.kinetic_symm ε γ (band_symm J (sectionMeas w))
  exact (QuadraticOn.sq_norm LinearMap.id).sub (QuadraticOn.operator _ h)

theorem inertial_bounds (J : ℝ) (he : ε ≤ 1/8) (hg : γ ≤ 1/8)
    (v : sectionSpace (sectionMeas w)) :
    0 ≤ inertial a w J v ∧ inertial a w J v ≤ ‖v‖^2 := by
  obtain ⟨h₁,h₂⟩ := (physical a w).kinetic_bounds a.scale.eps he a.scale.kinetic hg
    (band_positive J (sectionMeas w)) (band_contract J (sectionMeas w)) v
  unfold inertial
  constructor <;> linarith only [h₁,h₂,sq_nonneg ‖v‖]

theorem rep_mass {m : ℕ} {u : E m → ℝ} {v : RealSpace m} (hv : u =ᵐ[volume] v) :
    ‖v‖^2 = mass u := by
  rw [← Translation.integral_norm_sq,mass]
  exact integral_congr_ae (hv.symm.mono fun _ ht => congrArg (· ^ 2) ht)

theorem elastic_nonneg (v : core (sectionMeas w)) : 0 ≤ elastic a w v := by
  have hv := core_profile v.property a.scale.kinetic.le a.scale.kineticSmall (penaltySet a w)
  have hp := (physical a w).adjusted_le a.scale.eps (sectionForm γ (penaltySet a w)) v.val
  have h := low_le_mass (section_integrable _ w.regular.finite v.val) (Lp.memLp _)
  rw [← rep_mass (v := v.val.val) EventuallyEq.rfl] at h
  exact sub_nonneg.mpr (hp.trans (hv.1.trans h))

theorem elastic_upper {v : core (sectionMeas w)} {T : Set (E (d-1))}
    (hu : u ∈ testFunctions T) (hv : u =ᵐ[volume] v.val.val) :
    elastic a w v ≤ energy u + (γ + penalty ε) * mass u := by
  have hg := a.scale.kinetic
  have hp : 0 ≤ penalty ε := by have := a.scale.eps; unfold penalty; positivity
  have hl : 0 ≤ multiplier high u := integral_nonneg fun _ =>
    mul_nonneg (le_max_right _ _) (sq_nonneg _)
  have hm : ‖v.val‖^2 = mass u := rep_mass hv
  have hc : ‖(physical a w).coeff v.val‖^2 ≤ mass u := by
    rw [← hm]
    apply pow_le_pow_left₀ (norm_nonneg _)
    exact ((physical a w).analyze _).trans_eq ((sectionMetric (sectionMeas w)).norm_ext v.val)
  rw [elastic,Packets.adjusted,hm,sectionForm,← multiplier_congr hv,
    ← multiplier_congr hv]
  have hz : penaltyMass γ (penaltySet a w) v.val.val = penaltyMass γ (penaltySet a w) u := by
    unfold penaltyMass
    rw [portion_congr hv]
  rw [hz]
  linarith only [form_eq hu,mul_nonneg hg.le hl,
    height_penalty_le hu hg.le (penaltySet a w),mul_le_mul_of_nonneg_left hc hp]

end DrumProof.Grid.Mask.PhysicalSlice
