-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.LocalWindow

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open MeasureTheory Filter
open scoped ENNReal InnerProductSpace Topology

set_option autoImplicit false

namespace Local

/-- The Fourier translation formula extends to all of real L² by Schwartz density. -/
theorem shift_all {m : ℕ} (z : E m) (u : RealSpace m) :
    ∀ᵐ ξ, fourierEmbedding m (shiftBy z u) ξ =
      Real.fourierChar (-⟪z,ξ⟫_ℝ) • fourierEmbedding m u ξ := by
  obtain ⟨w,hw,hu⟩ := mem_closure_iff_seq_limit.mp
    ((SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) u)
  have hi (n : ℕ) : Integrable (w n) := by
    obtain ⟨f,hf⟩ := hw n
    rw [← hf]
    exact f.integrable.congr (f.coeFn_toLp two_ne_zero volume).symm
  -- Pass to a common subsequence for the two Fourier transforms.
  have hF := (fourierEmbedding m).continuous.tendsto
  have h₁ := tendstoInMeasure_of_tendsto_Lp ((hF u).comp hu)
  have h₂ := tendstoInMeasure_of_tendsto_Lp
    ((hF _).comp (((shiftBy z).continuous.tendsto u).comp hu))
  obtain ⟨a,ha,hae⟩ := h₁.exists_seq_tendsto_ae
  obtain ⟨b,hb,hbe⟩ := (h₂.comp ha.tendsto_atTop).exists_seq_tendsto_ae
  filter_upwards [hae,hbe,ae_all_iff.mpr (fun n => shift_transform z (w n) (hi n))]
    with ξ h h' he
  exact tendsto_nhds_unique_of_eventuallyEq h'
    ((h.comp hb.tendsto_atTop).const_smul (Real.fourierChar (-⟪z,ξ⟫_ℝ)))
    (Eventually.of_forall fun n => he (a (b n)))

theorem phase_step {m : ℕ} {v ξ : E m} (hv : ‖v‖ = 1) (hξ : kin ξ ≤ 1) :
    ‖1 - (Real.fourierChar (⟪(1/4:ℝ) • v,ξ⟫_ℝ) : ℂ)‖ ≤ 1/2 := by
  have h := Translation.phase_le (-((1/4:ℝ) • v)) ξ 1
  rw [inner_neg_left,neg_neg,Circle.smul_def,smul_eq_mul,mul_one,norm_one,one_pow,
    mul_one,norm_neg,norm_smul,hv,mul_one,Real.norm_eq_abs,sq_abs] at h
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [h,hξ]

end Local

end DrumProof.Grid.Frequency
