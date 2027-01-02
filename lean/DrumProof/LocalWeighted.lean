-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.LocalWindow
public import DrumProof.RealRepresentative
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter
open scoped ENNReal FourierTransform ComplexConjugate

set_option autoImplicit false

namespace Local
variable {m : ℕ} {S : Set (E m)}

private theorem angular_rescale (b : ℝ → ℝ) (u : E m → ℝ) :
    (fun ξ => b (‖ξ‖^2) * ‖amplitude u ξ‖^2) =
      fun ξ => ((2*π)^m)⁻¹ * (b (kin ((2*π)⁻¹ • ξ)) * ‖𝓕 (toC u) ((2*π)⁻¹ • ξ)‖^2) := by
  funext ξ
  rw [amplitude_norm,kin,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
    ← mul_assoc (2*π),mul_inv_cancel₀ (by positivity),one_mul,mul_left_comm]

private theorem signal_mem {hS : MeasurableSet S} {v : sectionSpace hS} (hv : v ∈ core hS)
    (hi : Integrable v.val) :
    MemLp (fun ξ => √(weight (kin ξ)) • fourierEmbedding m v.val ξ) 2 := by
  obtain ⟨u,hu,he⟩ := hv
  have hw := weight_integrable hu
  rw [amplitude_congr he,angular_rescale] at hw
  let F := fun ξ : E m => weight (kin ξ) * ‖𝓕 (toC v.val) ξ‖^2
  have hF : Integrable F := by
    apply (integrable_comp_smul_iff volume F (by positivity : (2*π)⁻¹ ≠ 0)).mp
    exact (integrable_const_mul_iff
      (isUnit_iff_ne_zero.mpr (by positivity : ((2*π)^m)⁻¹ ≠ 0)) _).mp hw
  have hm : Measurable (fun ξ : E m => √(weight (kin ξ))) := by unfold weight high f kin; fun_prop
  apply (memLp_two_iff_integrable_sq_norm
    (hm.aestronglyMeasurable.smul (Lp.aestronglyMeasurable (fourierEmbedding m v.val)))).mpr
  apply hF.congr
  filter_upwards [embedding_ae _ hi] with ξ h
  change F ξ = ‖√(weight (kin ξ)) • fourierEmbedding m v.val ξ‖^2
  unfold F
  rw [h,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,sq_sqrt (weight_nonneg _)]

/-- The wall norm with zero penalty is the physical norm of a real signal.
Its mass above the unit frequency is exactly the high-frequency excess. -/
theorem signal (hS : MeasurableSet S) (hf : volume S ≠ ⊤) {v : sectionSpace hS}
    (hv : v ∈ core hS) :
    ∃ g : RealSpace m,
      (∀ᵐ ξ, fourierEmbedding m g ξ = √(weight (kin ξ)) • fourierEmbedding m v.val ξ) ∧
      ‖g‖^2 = wallControl (1/4) 0 v ^ 2 ∧
      (∫ ξ, if 1 < kin ξ then ‖fourierEmbedding m g ξ‖^2 else 0) = multiplier high v.val := by
  have hi := section_integrable hS hf v
  let x := (signal_mem hv hi).toLp _
  have hx : ∀ᵐ ξ, x ξ = √(weight (kin ξ)) • fourierEmbedding m v.val ξ :=
    (signal_mem hv hi).coeFn_toLp
  have hr : Reality x := by
    have hn : ∀ᵐ ξ, x (-ξ) = √(weight (kin (-ξ))) • fourierEmbedding m v.val (-ξ) :=
      (Measure.measurePreserving_neg (volume : Measure (E m))).quasiMeasurePreserving.ae hx
    filter_upwards [hn,hx,real_transform v.val hi] with ξ h₁ h₂ h₃
    rw [h₁,h₂,h₃,show kin (-ξ) = kin ξ by simp [kin]]
    simp [Complex.real_smul]
  obtain ⟨g,hg⟩ := reality_rep hr
  rw [← hg] at hx
  have hs : ∀ᵐ ξ, ‖fourierEmbedding m g ξ‖^2 =
      weight (kin ξ) * ‖fourierEmbedding m v.val ξ‖^2 := by
    filter_upwards [hx] with ξ h
    rw [h,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,sq_sqrt (weight_nonneg _)]
  refine ⟨g,hx,?_,?_⟩
  · rw [← (fourierEmbedding m).norm_map g,← norm_integral,integral_congr_ae hs,
      weight_integral v hi,wall_control_sq (by positivity)]
    simp [wallPenalty]
  let F := fun ξ : E m => high (kin ξ) * ‖𝓕 (toC v.val) ξ‖^2
  rw [multiplier,angular_rescale,integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg volume F (by positivity),smul_eq_mul,
    ← mul_assoc,finrank_euclideanSpace_fin,inv_mul_cancel₀ (by positivity),one_mul]
  apply integral_congr_ae
  filter_upwards [hs,embedding_ae _ hi] with ξ h h'
  unfold F
  rw [h,h']
  by_cases hk : 1 < kin ξ
  · simp [hk,weight,f,max_eq_right (sub_nonpos.mpr hk.le)]
  simp [hk,high,max_eq_right (sub_nonpos.mpr (le_of_not_gt hk))]

/-- On the lower band the weight equals the hemisphere symbol, and on
the upper band the root vanishes. -/
theorem signal_root {hS : MeasurableSet S} {v : sectionSpace hS} {g : RealSpace m}
    (hg : ∀ᵐ ξ, fourierEmbedding m g ξ = √(weight (kin ξ)) • fourierEmbedding m v.val ξ) :
    root m (fourierEmbedding m g) = hemisphere m (fourierEmbedding m v.val) := by
  apply Lp.ext
  filter_upwards [root_ae (fourierEmbedding m g),root_ae (fourierEmbedding m v.val),
    root_ae (root m (fourierEmbedding m v.val)),hg] with ξ h₁ h₂ h₃ h
  rw [hemisphere,LinearMap.comp_apply,h₁,h₃,h₂,h]
  rcases le_total (kin ξ) 1 with hk|hk
  · simp [symbol,weight,high,max_eq_right (sub_nonpos.mpr hk)]
  simp [symbol,f,max_eq_right (sub_nonpos.mpr hk)]

end Local

end DrumProof.Grid.Frequency
