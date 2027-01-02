-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.LeakLayer
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open MeasureTheory Set Real Filter Metric
open scoped InnerProductSpace ENNReal FourierTransform

variable {m : ℕ} {S : Set (E m)} (hS : MeasurableSet S) (hf : volume S ≠ ⊤)

include hS hf in
theorem joint_layer : Integrable
    (fun p : E m × E m => layer p.1 p.2 * power S p.2) (volume.prod volume) := by
  have hp := (power_integrable hS hf).1
  apply ((phase_integral m).1.mul_prod hp).mono_nonneg
  · exact ((layer_meas m).mul (((spectrum_continuous hS hf).norm.pow 2).measurable.comp
      measurable_snd)).aestronglyMeasurable
  · exact Eventually.of_forall fun _ => mul_nonneg (layer_bound _ _).1 (sq_nonneg _)
  exact Eventually.of_forall fun _ => mul_le_mul_of_nonneg_right (layer_bound _ _).2 (sq_nonneg _)

include hS hf in
theorem joint_shell (J : ℝ) : Integrable (fun p : E m × E m => shiftedPower S p.1 p.2)
    (volume.prod (volume.restrict (shell m J))) := by
  have : IsFiniteMeasure (volume.restrict (shell m J)) :=
    ⟨by simpa using (shell_finite m J).lt_top⟩
  have hc := spectrum_continuous hS hf
  apply ((phase_integral m).1.mul_prod (integrable_const (vol S ^ 2))).mono_nonneg
  · apply Continuous.aestronglyMeasurable
    unfold shiftedPower f kin
    fun_prop
  · exact Eventually.of_forall fun _ => mul_nonneg (sqrt_nonneg _) (by positivity)
  apply Eventually.of_forall
  intro x
  apply mul_le_mul_of_nonneg_left _ (show 0 ≤ f (kin x.1) from sqrt_nonneg _)
  linarith only [pow_le_pow_left₀ (norm_nonneg _) (spectrum_bound hS (x.1+x.2)) 2,
    pow_le_pow_left₀ (norm_nonneg _) (spectrum_bound hS (x.1-x.2)) 2]

include hS hf in
theorem vertical (J : ℝ) (z : E m) :
    (∫ ξ in shell m J, shiftedPower S z ξ) ≤ ∫ y, layer z y * power S y := by
  let g := fun y => layer z y * power S y
  have hg : Integrable g := by
    apply ((power_integrable hS hf).1.const_mul (f (kin z))).mono_nonneg
    · exact (((layer_meas m).comp (measurable_const.prodMk measurable_id)).mul
        ((spectrum_continuous hS hf).norm.pow 2).measurable).aestronglyMeasurable
    · exact Eventually.of_forall fun _ => mul_nonneg (layer_bound _ _).1 (sq_nonneg _)
    exact Eventually.of_forall fun _ => mul_le_mul_of_nonneg_right (layer_bound _ _).2 (sq_nonneg _)
  have h₁ : Integrable (fun ξ => g (z+ξ)) :=
    (measurePreserving_add_left volume z).integrable_comp_of_integrable hg
  have h₂ : Integrable (fun ξ => g (z-ξ)) :=
    (volume.measurePreserving_sub_left z).integrable_comp_of_integrable hg
  have hh : Integrable (fun ξ => (g (z+ξ)+g (z-ξ))/2) := (h₁.add h₂).div_const _
  have he : (∫ ξ in shell m J, shiftedPower S z ξ) =
      ∫ ξ in shell m J, (g (z+ξ)+g (z-ξ))/2 := by
    apply setIntegral_congr_fun (shell_meas J m)
    intro ξ hξ
    obtain ⟨ha,hb⟩ := crossing z hξ
    dsimp only [g,shiftedPower,power]
    rw [ha,hb]
    ring
  rw [he]
  have hn (y) : 0 ≤ g y := mul_nonneg (layer_bound _ _).1 (sq_nonneg _)
  refine (setIntegral_le_integral hh (Eventually.of_forall fun ξ =>
    div_nonneg (add_nonneg (hn _) (hn _)) (by norm_num))).trans_eq ?_
  rw [integral_div,integral_add h₁ h₂,integral_add_left_eq_self,integral_sub_left_eq_self]
  exact add_self_div_two _

theorem leak_integral (J : ℝ) :
    IntegrableOn (rowSize hS hf) (shell m J) ∧
    Integrable (fun y => lossWindow y * power S y) ∧
    (∫ ξ in shell m J, rowSize hS hf ξ) ≤ ∫ y, lossWindow y * power S y := by
  have hs := joint_shell hS hf J
  have hl := joint_layer hS hf
  have h₁ := hs.integral_prod_right
  have h₂ := hl.integral_prod_right
  have h₃ := (integral_prod_symm _ hs).symm.trans (integral_prod _ hs)
  have h₄ := (integral_prod_symm _ hl).symm.trans (integral_prod _ hl)
  have hr ξ := (row_shift hS hf ξ).2
  rw [funext hr]
  simp only [lossWindow,integral_mul_const] at h₂ h₄ ⊢
  exact ⟨h₁,h₂,h₃.trans_le ((integral_mono hs.integral_prod_left hl.integral_prod_left
    (vertical hS hf J)).trans_eq h₄.symm)⟩

end DrumProof.Grid.Frequency
