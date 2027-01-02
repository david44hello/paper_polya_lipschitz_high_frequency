-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.FreeMetric
public import DrumProof.EndpointMask
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open MeasureTheory Filter Metric
open scoped FourierTransform

set_option autoImplicit false

/-- A unit vector supported in the unit ball with positive free energy.
Before L² normalization, both the Fourier transform of the bump and the
multiplier equal one at zero. -/
theorem exists_boundary_bump (m : ℕ) :
    ∃ χ : RealSpace m, Mask.Supported χ (ball 0 1) ∧ ‖χ‖ = 1 ∧
      0 < ‖root m (fourierEmbedding m χ)‖^2 := by
  let b : ContDiffBump (0 : E m) := ⟨1/2, 1, by norm_num, by norm_num⟩
  have hm : MemLp (b.normed volume) 2 volume :=
    b.continuous_normed.memLp_of_hasCompactSupport b.hasCompactSupport_normed
  let u : RealSpace m := hm.toLp _
  have he : ⇑u =ᵐ[volume] b.normed volume := hm.coeFn_toLp
  have hi : Integrable u := b.integrable_normed.congr he.symm
  have hint : (∫ x, u x) = 1 := (integral_congr_ae he).trans b.integral_normed
  have hzero : 𝓕 (toC u) 0 = 1 := by
    simp [Real.fourier_eq', toC, integral_complex_ofReal, hint]
  have hF : Continuous (𝓕 (toC u)) :=
    VectorFourier.fourierIntegral_continuous (L := innerₗ (E m)) Real.continuous_fourierChar
      continuous_inner (Complex.ofRealCLM.integrable_comp hi)
  have hroot : root m (fourierEmbedding m u) ≠ 0 := by
    intro h
    have hae : (fun ξ => symbol ξ • 𝓕 (toC u) ξ) =ᵐ[volume] 0 := by
      filter_upwards [root_ae (fourierEmbedding m u), embedding_ae u hi,
        Lp.eq_zero_iff_ae_eq_zero.mp h] with ξ hr hf hz
      rw [← hf, ← hr, hz]
    have hc : Continuous (symbol (m := m)) := by unfold symbol f kin; fun_prop
    have heq := Measure.eq_of_ae_eq hae (hc.smul hF) continuous_zero
    have hz := congrFun heq 0
    simp [hzero, symbol, f, kin] at hz
  have hu : 0 < ‖u‖ := norm_pos_iff.mpr fun h => hroot (by rw [h, map_zero, map_zero])
  refine ⟨‖u‖⁻¹ • u, ?_, ?_, ?_⟩
  · filter_upwards [he, Lp.coeFn_smul ‖u‖⁻¹ u] with x hx hs hn
    have hz : b.normed volume x = 0 := by
      by_contra h
      exact hn ((b.support_normed_eq (μ := volume)).subset (Function.mem_support.mpr h))
    rw [hs, Pi.smul_apply, hx, hz, smul_zero]
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu), inv_mul_cancel₀ hu.ne']
  rw [map_smul, map_smul]
  exact sq_pos_of_pos (norm_pos_iff.mpr (smul_ne_zero (inv_ne_zero hu.ne') hroot))

end DrumProof.Grid.Frequency
