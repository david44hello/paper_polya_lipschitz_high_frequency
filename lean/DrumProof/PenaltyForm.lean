-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.SectionForm
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open MeasureTheory Set Filter Phase
open scoped ENNReal FourierTransform

variable {m : ℕ} {S : Set (E m)} {hS : MeasurableSet S}

theorem inverse_smul (c : ℝ) (g : E m → ℂ) : inverse (c • g) = c • inverse g := by
  funext x
  simp only [inverse,evaluate,Pi.smul_apply,mul_smul_comm,integral_smul,Complex.smul_re]

theorem core_integrable {v : sectionSpace hS} (hv : v ∈ core hS) :
    Integrable (amplitude v.val) := by
  obtain ⟨u,hu,he⟩ := hv
  rw [← amplitude_congr he]
  exact amplitude_integrable hu

theorem core_portion_mem {v : sectionSpace hS} (hv : v ∈ core hS)
    {A : Set (E m)} (ha : MeasurableSet A) : MemLp (portion A v.val) 2 := by
  obtain ⟨u,hu,he⟩ := hv
  rw [← portion_congr he]
  have hc : Continuous (portion A u) := inverse_continuous ((amplitude_integrable hu).indicator ha)
  exact (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr (portion_energy hu ha).1

def portionMap (hS : MeasurableSet S) (hf : volume S ≠ ⊤)
    {A : Set (E m)} (ha : MeasurableSet A) :
    core hS →ₗ[ℝ] E m → ℝ where
  toFun v := portion A v.val.val
  map_add' v w := by
    have he : amplitude (v+w).val.val = amplitude v.val.val + amplitude w.val.val :=
      (coreAmplitude hS hf).map_add v w
    unfold portion
    rw [he,Set.indicator_add',inverse_add ((core_integrable v.property).indicator ha)
      ((core_integrable w.property).indicator ha)]
  map_smul' c v := by
    have he : amplitude (c • v).val.val = c • amplitude v.val.val :=
      (coreAmplitude hS hf).map_smul c v
    have hh : A.indicator (c • amplitude v.val.val) = c • A.indicator (amplitude v.val.val) := by
      funext ξ
      by_cases hx : ξ ∈ A <;> simp [hx]
    unfold portion
    rw [he,hh,inverse_smul]
    rfl

theorem integral_quad {Y : Type} [AddCommGroup Y] [Module ℝ Y]
    {ν : Measure (E m)} (P : Y →ₗ[ℝ] E m → ℝ) (h : ∀ v, MemLp (P v) 2 ν) :
    QuadraticOn (fun v => ∫ y, (P v y)^2 ∂ν) := by
  have hh := QuadraticOn.sq_norm (realize P h)
  simp_rw [realized_norm,Real.norm_eq_abs,sq_abs] at hh
  exact hh

theorem portion_apply (hS : MeasurableSet S) (hf : volume S ≠ ⊤)
    {A : Set (E m)} (ha : MeasurableSet A) (v : core hS) :
    portionMap hS hf ha v = portion A v.val.val := rfl

theorem pull_portion {Y : Type} [AddCommGroup Y] [Module ℝ Y]
    (u : Y → E m → ℝ) (h : ∀ v, ∃ w ∈ testFunctions S, w =ᵐ[volume] u v)
    {A : Set (E m)} (ha : MeasurableSet A) (ν : Measure (E m)) (hν : ν ≤ volume)
    (P : Y →ₗ[ℝ] E m → ℝ) (he : ∀ v, P v = portion A (u v)) :
    QuadraticOn (fun v => ∫ ξ, portion A (u v) ξ ^ 2 ∂ν) := by
  have hm (v : Y) : MemLp (P v) 2 ν := by
    obtain ⟨w,hw,hw'⟩ := h v
    rw [he,← portion_congr hw']
    apply MemLp.mono_measure hν
    have hc : Continuous (portion A w) := inverse_continuous ((amplitude_integrable hw).indicator ha)
    exact (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr (portion_energy hw ha).1
  have hh := integral_quad (ν := ν) P hm
  simp_rw [he] at hh
  exact hh

theorem portion_quad (hS : MeasurableSet S) (hf : volume S ≠ ⊤)
    {A : Set (E m)} (ha : MeasurableSet A) (ν : Measure (E m)) (hν : ν ≤ volume) :
    QuadraticOn (fun v : core hS => ∫ ξ, portion A v.val.val ξ ^ 2 ∂ν) := by
  let u : core hS → E m → ℝ := fun v => v.val.val
  have h (v : core hS) : ∃ w ∈ testFunctions S, w =ᵐ[volume] u v := v.property
  exact pull_portion (S := S) u h ha ν hν (portionMap hS hf ha) (portion_apply hS hf ha)

theorem form_quad (hS : MeasurableSet S) (hf : volume S ≠ ⊤)
    (γ : ℝ) (Z : Set (E m)) :
    QuadraticOn (fun v : core hS => sectionForm γ Z v.val) := by
  have h₁ := core_multiplier_quad hS hf square (by unfold square f; fun_prop)
    (fun _ => sq_nonneg _) (fun _ hu => by
      have := spectrum_finite hu
      exact integrable_sq (spectrum_moment hu).1)
  have h₂ := core_multiplier_quad hS hf high (by unfold high; fun_prop)
    (fun _ => le_max_right _ _) (fun _ hu => by
      have := spectrum_finite hu
      exact integrable_high (spectrum_moment hu).1)
  have h₃ := portion_quad hS hf (middle_meas m) (volume.restrict Z) Measure.restrict_le_self
  exact (h₁.sub (h₂.mul (1-γ))).sub (h₃.mul γ)

end DrumProof.Grid.Frequency
