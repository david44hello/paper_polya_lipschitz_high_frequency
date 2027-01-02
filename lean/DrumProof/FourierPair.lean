-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.RoughTrace
public import DrumProof.FlatMask
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped InnerProductSpace FourierTransform

set_option autoImplicit false

namespace BV

private theorem pair_bound {m : ℕ} {U : Set (E m)} {u : E m → ℝ}
    (hu : u ∈ testFunctions U) {v : RealSpace m} (hv : ⇑v =ᵐ[volume] u)
    (w : FourierSpace m) :
    ⟪fourierEmbedding m v,w⟫_ℝ ≤
      (1/128) * mass u + (1/8) * ‖w‖^2 +
        32 * (∫ ξ in ball (0 : E m) 16, ‖w ξ‖^2) + (1/1024) * energy u := by
  have hi := (hu.1.continuous.integrable_of_hasCompactSupport hu.2.1).congr hv.symm
  have hf : ⇑(fourierEmbedding m v) =ᵐ[volume] 𝓕 (toC u) :=
    (embedding_ae v hi).trans (Eventually.of_forall fun ξ =>
      Real.fourier_congr_ae (hv.fun_comp Complex.ofReal) ξ)
  obtain ⟨hm,hm'⟩ := mass_eq_fourier hu
  obtain ⟨hk,hk'⟩ := energy_eq_fourier hu
  have hw := (Lp.memLp w).norm.integrable_sq
  have hb : MeasurableSet (ball (0 : E m) 16) := measurableSet_ball
  have h₁ := hm.const_mul (1/128 : ℝ)
  have h₂ := hw.const_mul (1/8 : ℝ)
  have h₃ := (hw.indicator hb).const_mul (32 : ℝ)
  have h₄ := hk.const_mul (1/1024 : ℝ)
  have h₁₂ := h₁.add h₂
  have h₁₂₃ := h₁₂.add h₃
  simp only [Pi.add_def] at h₁₂ h₁₂₃
  rw [L2.inner_def,hm',← norm_integral,hk',← integral_indicator hb,
    ← integral_const_mul,← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_add h₁ h₂,← integral_add h₁₂ h₃,← integral_add h₁₂₃ h₄]
  refine integral_mono_ae (L2.integrable_inner (𝕜 := ℝ) _ _) (h₁₂₃.add h₄) ?_
  filter_upwards [hf] with ξ hξ
  rw [hξ]
  refine (real_inner_le_norm _ _).trans ?_
  by_cases h : ξ ∈ ball (0 : E m) 16
  · rw [indicator_of_mem h]
    have hn : 0 ≤ kin ξ := sq_nonneg _
    linarith only [sq_nonneg (‖𝓕 (toC u) ξ‖ - 64 * ‖w ξ‖),sq_nonneg ‖w ξ‖,
      mul_nonneg hn (sq_nonneg ‖𝓕 (toC u) ξ‖)]
  rw [indicator_of_notMem h]
  have hr : 16 ≤ ‖ξ‖ := by simpa only [mem_ball,dist_zero_right,not_lt] using h
  have ht : 64 ≤ 2*π*‖ξ‖ := by
    linarith only [mul_le_mul_of_nonneg_left hr pi_pos.le,pi_gt_three]
  have hl : 2048 ≤ kin ξ := by
    unfold kin
    linarith only [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 64) ht 2]
  linarith only [sq_nonneg (4 * ‖𝓕 (toC u) ξ‖ - ‖w ξ‖),sq_nonneg ‖𝓕 (toC u) ξ‖,
    mul_le_mul_of_nonneg_right hl (sq_nonneg ‖𝓕 (toC u) ξ‖)]

/-- Small low-frequency mass of the masked function forces small mass on Z. -/
theorem pair {m : ℕ} {U Z : Set (E m)} (hz : MeasurableSet Z)
    {u : E m → ℝ} (hu : u ∈ testFunctions U) (he : energy u < 3/2 * mass u)
    {v : RealSpace m} (hv : ⇑v =ᵐ[volume] u)
    (h : (∫ ξ in ball (0 : E m) 16, ‖fourierEmbedding m (mask hz v) ξ‖^2) ≤
      (1/256) * ‖mask hz v‖^2) :
    (∫ y in Z, (u y)^2) ≤ mass u/32 := by
  have hm : (∫ y in Z, (u y)^2) = ‖mask hz v‖^2 := by
    rw [Flat.mask_weight]
    exact integral_congr_ae (ae_restrict_of_ae (hv.symm.fun_comp (fun x : ℝ => x^2)))
  have hp : ⟪v,mask hz v⟫_ℝ = ‖mask hz v‖^2 := by
    rw [← real_inner_self_eq_norm_sq,← sub_eq_zero,← inner_sub_left,mask_sub]
    exact Mask.disjoint_inner ((section_iff hz.compl _).mp (mask_supported hz.compl v))
      ((section_iff hz _).mp (mask_supported hz v)) disjoint_compl_left
  have hb := pair_bound hu hv (fourierEmbedding m (mask hz v))
  rw [(fourierEmbedding m).inner_map_map,hp,(fourierEmbedding m).norm_map] at hb
  rw [hm]
  have hn : 0 ≤ mass u := integral_nonneg fun _ => sq_nonneg _
  linarith only [hb,h,he,hn]

end BV

end DrumProof.Grid.Frequency
