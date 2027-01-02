-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.SectionSpace
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open MeasureTheory Set Real Filter
open scoped InnerProductSpace ENNReal FourierTransform

variable {m : ℕ} {S : Set (E m)} (hS : MeasurableSet S) (hf : volume S ≠ ⊤)

def component (hf : volume S ≠ ⊤) (ξ : E m) (F : ℂ →L[ℝ] ℝ) : sectionSpace hS := by
  have hi := F.comp_memLp' (plane_mem hS hf ξ)
  refine ⟨hi.toLp _,(section_iff hS _).mpr ?_⟩
  filter_upwards [hi.coeFn_toLp] with x hx
  intro hn
  rw [hx,Function.comp_apply,plane,indicator_of_notMem hn,map_zero]

theorem component_ae (ξ : E m) (F : ℂ →L[ℝ] ℝ) :
    ⇑(component hS hf ξ F).val =ᵐ[volume] fun x => F (plane S ξ x) :=
  (F.comp_memLp' (plane_mem hS hf ξ)).coeFn_toLp

theorem transform_formula (u : sectionSpace hS) (ξ : E m) :
    𝓕 (toC u.val) ξ = ∫ x, u.val x • plane S ξ x := by
  rw [Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards [section_support hS u] with x hx
  by_cases h : x ∈ S
  · rw [plane,indicator_of_mem h,Complex.real_smul,smul_eq_mul,mul_comm]
    rfl
  rw [hx h,zero_smul,toC,hx h,Complex.ofReal_zero,smul_zero]

theorem component_pair (u : sectionSpace hS) (ξ : E m) (F : ℂ →L[ℝ] ℝ) :
    ⟪u,component hS hf ξ F⟫_ℝ = F (𝓕 (toC u.val) ξ) := by
  have hi : Integrable (fun x => u.val x • plane S ξ x) := by
    have h := (Complex.ofRealCLM.comp_memLp u.val).integrable_mul (plane_mem hS hf ξ)
    exact h.congr (Eventually.of_forall fun x => by
      simp only [Complex.real_smul,Pi.mul_apply,Function.comp_apply,Complex.ofRealCLM_apply])
  rw [transform_formula hS,← F.integral_comp_comm hi]
  change ⟪u.val,(component hS hf ξ F).val⟫_ℝ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [component_ae hS hf ξ F] with x hx
  rw [hx,map_smul,Real.inner_apply,smul_eq_mul,mul_comm]

theorem component_norm (ξ : E m) (F : ℂ →L[ℝ] ℝ) :
    ‖component hS hf ξ F‖^2 = ∫ x, F (plane S ξ x)^2 := by
  exact output_sq (component_ae hS hf ξ F)

theorem components_total (ξ : E m) :
    ‖component hS hf ξ Complex.reCLM‖^2 + ‖component hS hf ξ Complex.imCLM‖^2 = vol S := by
  have hi (F : ℂ →L[ℝ] ℝ) : Integrable (fun x => F (plane S ξ x)^2) :=
    (F.comp_memLp' (plane_mem hS hf ξ)).integrable_sq
  rw [component_norm,component_norm,← integral_add (hi _) (hi _)]
  have he (x) : Complex.reCLM (plane S ξ x)^2 + Complex.imCLM (plane S ξ x)^2 =
      S.indicator (fun _ => (1:ℝ)) x := by
    rw [← plane_norm S ξ,Complex.sq_norm,Complex.normSq_apply,Complex.reCLM_apply,
      Complex.imCLM_apply,sq,sq]
  simp_rw [he]
  exact integral_indicator_one hS

include hf in
/-- Parseval on the real section space applied separately to the two real
components. Their squared masses add up to the volume of the section. -/
theorem fourier_parseval {ι : Type} (b : HilbertBasis ι ℝ (sectionSpace hS)) (ξ : E m) :
    HasSum (fun i => ‖𝓕 (toC (b i).val) ξ‖^2) (vol S) := by
  have h (F : ℂ →L[ℝ] ℝ) := b.hasSum_norm_inner_sq (component hS hf ξ F)
  have he := (h Complex.reCLM).add (h Complex.imCLM)
  rw [components_total] at he
  simpa only [Pi.add_apply,component_pair,Real.norm_eq_abs,sq_abs,
    Complex.reCLM_apply,Complex.imCLM_apply,Complex.sq_norm,Complex.normSq_apply,← sq] using he

end DrumProof.Grid.Frequency
