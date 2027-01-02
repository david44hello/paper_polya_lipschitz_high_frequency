-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.Variational
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Topology FourierTransform

namespace Translation
open Real
variable {d : ℕ} {U : Set (E d)}

lemma fourier_diff {f g : E d → ℂ} (hf : Integrable f) (hg : Integrable g) (ξ : E d) :
    𝓕 (f - g) ξ = 𝓕 f ξ - 𝓕 g ξ := by
  have hi (u : E d → ℂ) (hu : Integrable u) :
      Integrable (fun x => Real.fourierChar (-⟪x, ξ⟫) • u x) := by
    have hc : Continuous (fun x => Real.fourierChar (-⟪x, ξ⟫)) :=
      Real.continuous_fourierChar.comp ((continuous_id.inner continuous_const).neg)
    refine hu.norm.mono' (hc.aestronglyMeasurable.smul hu.aestronglyMeasurable) ?_
    exact Eventually.of_forall fun x => by simp [Circle.smul_def]
  rw [Real.fourier_eq, Real.fourier_eq f, Real.fourier_eq g,
    ← integral_sub (hi f hf) (hi g hg)]
  simp only [Pi.sub_apply, smul_sub]


theorem phase_le (q ξ : E d) (w : ℂ) :
    ‖w - Real.fourierChar (-⟪q,ξ⟫) • w‖^2 ≤ ‖q‖^2 * (kin ξ * ‖w‖^2) := by
  rw [Circle.smul_def,smul_eq_mul,← one_sub_mul,norm_mul, mul_pow,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [kin, ← mul_pow, norm_sub_rev,Real.fourierChar_apply,mul_comm _ Complex.I]
  have hh : ‖2 * π * (-⟪q,ξ⟫)‖ ≤ ‖q‖ * (2 * π * ‖ξ‖) := by
    rw [Real.norm_eq_abs,abs_mul,abs_neg,abs_of_pos (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (abs_real_inner_le_norm q ξ)
      (show 0 ≤ 2 * π by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) (Real.norm_exp_I_mul_ofReal_sub_one_le.trans hh) _

theorem translate_fourier (u : E d → ℝ) (q ξ : E d) :
    𝓕 (toC (fun x => u (x-q))) ξ = Real.fourierChar (-⟪q,ξ⟫) • 𝓕 (toC u) ξ := by
  have he : toC (fun x => u (x-q)) = toC u ∘ (fun v => v + -q) := by
    funext x
    simp [toC,sub_eq_add_neg]
  rw [he,← inner_neg_left]
  exact congrFun (VectorFourier.fourierIntegral_comp_add_right
    Real.fourierChar volume (innerₗ (E d)) (toC u) (-q)) ξ

/-- The exact Sobolev translation inequality for smooth compactly supported tests. -/
theorem smooth_sq {u : E d → ℝ} (h : u ∈ testFunctions U) (q : E d) :
    (∫ x, (u x - u (x-q))^2) ≤ ‖q‖^2 * energy u := by
  let v := fun x => u (x-q)
  have hv : v ∈ testFunctions univ := by
    refine ⟨h.1.comp (contDiff_id.sub contDiff_const),?_,subset_univ _⟩
    simpa only [v,Homeomorph.coe_addRight,Function.comp_def,sub_eq_add_neg]
      using h.2.1.comp_homeomorph (Homeomorph.addRight (-q))
  have hi := (toC_integrable h).sub (toC_integrable hv)
  obtain ⟨hfi,hf⟩ := plancherel_core hi ((toC_memLp h).sub (toC_memLp hv))
  have he : (∫ x, (u x - u (x-q))^2) = ∫ x, ‖(toC u - toC v) x‖^2 := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply,toC,v,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  obtain ⟨hE,henergy⟩ := energy_eq_fourier h
  rw [he,← hf,henergy,← integral_const_mul]
  refine integral_mono hfi (hE.const_mul _) fun ξ => ?_
  rw [fourier_diff (toC_integrable h) (toC_integrable hv),translate_fourier]
  exact phase_le q ξ _

end Translation
end DrumProof
