-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.DeletionBound
public import DrumProof.QuadraticCoordinates
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open MeasureTheory Set Real Filter Phase
open scoped InnerProductSpace ENNReal FourierTransform

variable {m : ℕ} {S Z : Set (E m)} {hS : MeasurableSet S} {γ : ℝ} {u : E m → ℝ}

def square (t : ℝ) := f t ^ 2

/-- Modified energy in transverse angular frequencies. -/
def sectionForm (γ : ℝ) (Z : Set (E m)) (v : sectionSpace hS) :=
  multiplier square v.val - (1-γ)*multiplier high v.val - penaltyMass γ Z v.val

theorem form_eq (hu : u ∈ testFunctions S) :
    multiplier square u - multiplier high u = mass u - energy u := by
  have := spectrum_finite hu
  have h := physical_form (spectrum_moment hu).1
  rw [spectrum_mass hu,(spectrum_moment hu).2,
    spectrum_integral hu (b := fun t => f t ^ 2) (by unfold f; fun_prop),
    spectrum_integral hu (b := high) (by unfold high; fun_prop)] at h
  exact h.symm

theorem section_eq (γ : ℝ) (Z : Set (E m)) {v : sectionSpace hS}
    (hu : u ∈ testFunctions S) (he : u =ᵐ[volume] v.val) :
    sectionForm γ Z v = mass u - energy u + γ*multiplier high u - penaltyMass γ Z u := by
  unfold sectionForm penaltyMass
  rw [← multiplier_congr he,← multiplier_congr he,← portion_congr he,← form_eq hu]
  ring

theorem core_profile {v : sectionSpace hS} (hv : v ∈ core hS)
    (hg : 0 ≤ γ) (hg' : γ ≤ 1/2) (Z : Set (E m)) :
    sectionForm γ Z v ≤ multiplier f v.val ∧
    (0 < sectionForm γ Z v → control γ Z v ^ 2 ≤ 3 * multiplier f v.val) ∧
    ∀ s : ℝ, 0 < s → s ≤ 1/2 →
      sectionForm γ Z v - multiplier square v.val - s * multiplier f v.val ≤
        -s*control γ Z v ^ 2 := by
  obtain ⟨u,hu,he⟩ := hv
  have hG := control_sq hg Z v
  unfold penaltyMass at hG
  rw [← multiplier_congr he,← portion_congr he] at hG
  rw [← multiplier_congr he,← multiplier_congr he]
  exact smooth_profile hu hG (section_eq γ Z hu he) hg' (penalty_nonneg hg Z u)

theorem free_control {v : sectionSpace hS} (hv : v ∈ core hS) (hg : 0 ≤ γ) (Z : Set (E m)) :
    ‖(sectionMetric hS).free ((sectionMetric hS).J v)‖ ≤ control γ Z v := by
  obtain ⟨u,hu,he⟩ := hv
  have hi : Integrable v.val :=
    (hu.1.continuous.integrable_of_hasCompactSupport hu.2.1).congr he
  apply ((sectionMetric hS).contract _).trans
  apply le_of_sq_le_sq _ (show 0 ≤ control γ Z v from sqrt_nonneg _)
  rw [control_sq hg,← multiplier_congr he]
  change ‖root m (fourierEmbedding m v.val)‖^2 ≤ _
  rw [root_embedding _ hi,← multiplier_congr he]
  exact (mass_low_le hu).trans (le_add_of_nonneg_right (penalty_nonneg hg _ _))

private theorem weighted_quad {Y : Type} [AddCommGroup Y] [Module ℝ Y]
    (g : Y →ₗ[ℝ] E m → ℂ) (b : ℝ → ℝ) (hm : Measurable b) (hp : ∀ t, 0 ≤ b t)
    (hg : ∀ v, AEStronglyMeasurable (g v) volume)
    (hi : ∀ v, Integrable (fun ξ => b (‖ξ‖^2)*‖g v ξ‖^2)) :
    QuadraticOn (fun v => ∫ ξ, b (‖ξ‖^2)*‖g v ξ‖^2) := by
  let s := fun ξ : E m => b (‖ξ‖^2)
  have hs : Measurable s := hm.comp (measurable_norm.pow_const 2)
  have he v : (fun ξ => ‖weighted s g v ξ‖^2) = fun ξ => b (‖ξ‖^2) * ‖g v ξ‖^2 := by
    funext ξ
    change ‖(↑(√(s ξ)) : ℂ) * g v ξ‖^2 = _
    rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,sq_sqrt (hp _)]
  have hw v : MemLp (weighted s g v) 2 := by
    have hh : AEStronglyMeasurable (weighted s g v) volume :=
      (Complex.continuous_ofReal.measurable.comp
        (Real.continuous_sqrt.measurable.comp hs)).aestronglyMeasurable.mul (hg v)
    rw [memLp_two_iff_integrable_sq_norm hh,he]
    exact hi v
  have h := QuadraticOn.sq_norm (realize _ hw)
  simp_rw [realized_norm,he] at h
  exact h

def testInclusion (hS : MeasurableSet S) : (core hS) →ₗ[ℝ] RealSpace m where
  toFun v := v.val.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def coreAmplitude (hS : MeasurableSet S) (hf : volume S ≠ ⊤) :
    core hS →ₗ[ℝ] E m → ℂ :=
  transform (Y := ↥(core hS)) (m := m) (testInclusion hS)
    (fun v : core hS => section_integrable hS hf v.val)

theorem core_apply (hS : MeasurableSet S) (hf : volume S ≠ ⊤) (v : core hS) :
    coreAmplitude hS hf v = amplitude v.val.val := rfl

theorem pull_multiplier {Y : Type} [AddCommGroup Y] [Module ℝ Y]
    (u : Y → E m → ℝ) (h : ∀ v, ∃ w ∈ testFunctions S, w =ᵐ[volume] u v)
    (g : Y →ₗ[ℝ] E m → ℂ) (he : ∀ v, g v = amplitude (u v))
    (b : ℝ → ℝ) (hm : Measurable b) (hp : ∀ t, 0 ≤ b t)
    (hi : ∀ w ∈ testFunctions S, Integrable b (spectrum w)) :
    QuadraticOn (fun v => multiplier b (u v)) := by
  have hg (v) : AEStronglyMeasurable (g v) volume := by
    obtain ⟨w,hw,hw'⟩ := h v
    rw [he,← amplitude_congr hw']
    exact (amplitude_continuous hw).aestronglyMeasurable
  have hb (v) : Integrable (fun ξ => b (‖ξ‖^2) * ‖g v ξ‖^2) := by
    obtain ⟨w,hw,hw'⟩ := h v
    rw [he,← amplitude_congr hw']
    exact (spectrum_integrable_iff hw hm).mp (hi _ hw)
  have hh := weighted_quad g b hm hp hg hb
  simp_rw [he] at hh
  exact hh

theorem core_multiplier_quad (hS : MeasurableSet S) (hf : volume S ≠ ⊤) (b : ℝ → ℝ)
    (hm : Measurable b) (hp : ∀ t, 0 ≤ b t)
    (hi : ∀ u ∈ testFunctions S, Integrable b (spectrum u)) :
    QuadraticOn (fun v : core hS => multiplier b v.val.val) := by
  let u : core hS → E m → ℝ := fun v => v.val.val
  have h (v : core hS) : ∃ w ∈ testFunctions S, w =ᵐ[volume] u v := v.property
  exact pull_multiplier (S := S) u h (coreAmplitude hS hf) (core_apply hS hf) b hm hp hi

end DrumProof.Grid.Frequency
