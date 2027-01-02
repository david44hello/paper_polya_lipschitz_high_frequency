-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.LeakKernel
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open MeasureTheory Set Real Filter
open scoped InnerProductSpace ENNReal FourierTransform ComplexConjugate

variable {m : ℕ} {S : Set (E m)} (hS : MeasurableSet S) (hf : volume S ≠ ⊤)

def indicatorSpectrum (S : Set (E m)) := 𝓕 (S.indicator (fun _ => (1:ℂ)))

theorem plane_shift (ξ η : E m) :
    𝓕 (plane S ξ) η = indicatorSpectrum S (η+ξ) := by
  rw [indicatorSpectrum,Real.fourier_eq',Real.fourier_eq']
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  dsimp only [plane]
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx,indicator_of_mem hx,smul_eq_mul,smul_eq_mul,mul_one,
      ← Complex.exp_add,inner_add_right,mul_add,Complex.ofReal_add,add_mul]
  rw [indicator_of_notMem hx,indicator_of_notMem hx,smul_zero,smul_zero]

theorem plane_neg (ξ x : E m) : plane S (-ξ) x = conj (plane S ξ x) := by
  unfold plane
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx,indicator_of_mem hx,inner_neg_right,← Complex.exp_conj]
    simp [map_ofNat]
  rw [indicator_of_notMem hx,indicator_of_notMem hx,map_zero]

def evalComponent (hS : MeasurableSet S) (hf : volume S ≠ ⊤) (ξ : E m)
    (F : ℂ →L[ℝ] ℝ) := 𝓕 (toC (component hS hf ξ F).val)

theorem eval_pair (ξ η : E m) (c : ℂ)
    (h : ∀ x, (plane S ξ x).re + c * ((plane S ξ x).im : ℂ) = plane S η x) (z : E m) :
    indicatorSpectrum S (z+η) = evalComponent hS hf ξ Complex.reCLM z +
      c * evalComponent hS hf ξ Complex.imCLM z := by
  let u := toC (component hS hf ξ Complex.reCLM).val
  let v := toC (component hS hf ξ Complex.imCLM).val
  have hi (F) : Integrable (toC (component hS hf ξ F).val) :=
    Complex.ofRealCLM.integrable_comp (section_integrable hS hf _)
  have he : plane S η =ᵐ[volume] u + c • v := by
    filter_upwards [component_ae hS hf ξ Complex.reCLM,component_ae hS hf ξ Complex.imCLM]
      with x hx hy
    simp only [u,v,Pi.add_apply,Pi.smul_apply,toC,hx,hy,smul_eq_mul,
      Complex.reCLM_apply,Complex.imCLM_apply]
    exact (h x).symm
  have ha : 𝓕 (u+c • v) = 𝓕 u + 𝓕 (c • v) :=
    VectorFourier.fourierIntegral_add (L := innerₗ (E m)) Real.continuous_fourierChar
      continuous_inner (hi _) ((hi _).smul c)
  have hb : 𝓕 (c • v) = c • 𝓕 v :=
    VectorFourier.fourierIntegral_const_smul Real.fourierChar volume (innerₗ (E m)) v c
  rw [← plane_shift,Real.fourier_congr_ae he,ha,hb]
  rfl

theorem component_sum (ξ z : E m) :
    ‖evalComponent hS hf ξ Complex.reCLM z‖^2 + ‖evalComponent hS hf ξ Complex.imCLM z‖^2 =
      (‖indicatorSpectrum S (z+ξ)‖^2 + ‖indicatorSpectrum S (z-ξ)‖^2)/2 := by
  have h₁ (x) : ((plane S ξ x).re:ℂ) + Complex.I * ↑(plane S ξ x).im = plane S ξ x := by
    apply Complex.ext <;> simp
  have h₂ (x) : ((plane S ξ x).re:ℂ) + (-Complex.I) * ↑(plane S ξ x).im = plane S (-ξ) x := by
    rw [plane_neg]
    apply Complex.ext <;> simp
  rw [eval_pair hS hf ξ ξ _ h₁,sub_eq_add_neg,eval_pair hS hf ξ (-ξ) _ h₂,neg_mul,
    ← sub_eq_add_neg,parallelogram_law_with_norm ℂ,norm_mul,Complex.norm_I,one_mul]
  ring

theorem plane_integral (ξ : E m) (F : ℂ →L[ℝ] ℝ) :
    Integrable (fun z => f (kin z) * ‖evalComponent hS hf ξ F z‖^2) ∧
    planeSize hS hf ξ F = ∫ z, f (kin z) * ‖evalComponent hS hf ξ F z‖^2 := by
  let u := (component hS hf ξ F).val
  let x := fourierEmbedding m u
  have hi : Integrable u := section_integrable hS hf _
  have he : (fun z => ‖root m x z‖^2) =ᵐ[volume]
      fun z => f (kin z) * ‖evalComponent hS hf ξ F z‖^2 := by
    filter_upwards [root_ae x,embedding_ae u hi] with z hz hz'
    rw [hz,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,symbol_sq]
    exact congrArg (fun w => f (kin z)*‖w‖^2) hz'
  exact ⟨(Lp.memLp _).norm.integrable_sq.congr he,
    (norm_integral _).symm.trans (integral_congr_ae he)⟩

def shiftedPower (S : Set (E m)) (z ξ : E m) :=
  f (kin z) * ((‖indicatorSpectrum S (z+ξ)‖^2 + ‖indicatorSpectrum S (z-ξ)‖^2)/2)

theorem row_shift (ξ : E m) :
    Integrable (fun z => shiftedPower S z ξ) ∧
    rowSize hS hf ξ = ∫ z, shiftedPower S z ξ := by
  obtain ⟨hr,er⟩ := plane_integral hS hf ξ Complex.reCLM
  obtain ⟨hi,ei⟩ := plane_integral hS hf ξ Complex.imCLM
  unfold shiftedPower
  simp_rw [← component_sum hS hf ξ,mul_add]
  exact ⟨hr.add hi,by rw [rowSize,er,ei,integral_add hr hi]⟩

end DrumProof.Grid.Frequency
