-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.SectionCore
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Filter Metric
open scoped ContDiff ENNReal FourierTransform Convolution Pointwise

set_option autoImplicit false

namespace Rough

/-- Smoothing a masked core representative gives a core element supported
within twice the kernel radius of the mask. -/
theorem smooth {m : ℕ} {k : E m → ℝ} (hk : ContDiff ℝ ∞ k) (hc : HasCompactSupport k)
    {s : ℝ} (hs : 0 < s) (hr : ∀ x, k x ≠ 0 → ‖x‖ < s)
    {S K : Set (E m)} (hS : MeasurableSet S) (hf : volume S ≠ ⊤) (hK : MeasurableSet K)
    {v : sectionSpace hS} (hv : v ∈ core hS) :
    ∃ (T : Set (E m)) (ht : MeasurableSet T), volume T ≠ ⊤ ∧
      (∀ x ∈ T, ∃ z ∈ K, dist x z < 2*s) ∧
      ∃ w ∈ core ht, ∀ᵐ ξ, fourierEmbedding m w.val ξ =
        𝓕 (toC k) ξ * fourierEmbedding m (mask hK v.val) ξ := by
  obtain ⟨u,hu,he⟩ := hv
  let f := K.indicator u
  have hi : Integrable f := ((section_integrable hS hf v).congr he.symm).indicator hK
  have hm : ⇑(mask hK v.val) =ᵐ[volume] f := (mask_ae hK v.val).trans he.symm.indicator
  have hfc : HasCompactSupport f := hu.2.1.mono (by
    rw [show f = K.indicator u from rfl, Set.support_indicator]
    exact inter_subset_right)
  have hd : ContDiff ℝ ∞ (k ⋆ f) :=
    hc.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hk hi.locallyIntegrable
  have hcc : HasCompactSupport (k ⋆ f) := hc.convolution _ hfc
  have ht := (isClosed_tsupport (k ⋆ f)).measurableSet
  refine ⟨tsupport (k ⋆ f),ht,hcc.isCompact.measure_ne_top,?_,?_⟩
  · have hsub : Function.support (k ⋆ f) ⊆ thickening s K := by
      intro x hx
      obtain ⟨y,hy,z,hz,rfl⟩ := Set.mem_add.mp
        (support_convolution_subset (ContinuousLinearMap.lsmul ℝ ℝ) hx)
      refine mem_thickening_iff.mpr ⟨z,Set.support_indicator_subset hz,?_⟩
      rw [dist_eq_norm,add_sub_cancel_right]
      exact hr y hy
    intro x hx
    exact mem_thickening_iff.mp (cthickening_subset_thickening' (by positivity)
      (lt_two_mul_self hs) K (closure_thickening_subset_cthickening s K (closure_mono hsub hx)))
  obtain ⟨w,hw,hew⟩ := section_test ht (u := k ⋆ f) ⟨hd,hcc,Subset.rfl⟩
  refine ⟨w,hw,?_⟩
  have hconv : toC (k ⋆ f) = toC k ⋆[ContinuousLinearMap.mul ℂ ℂ] toC f := by
    funext x
    simp only [toC,convolution_lsmul,convolution_mul,smul_eq_mul,← integral_complex_ofReal,
      Complex.ofReal_mul]
  have hki : Integrable (toC k) :=
    Complex.ofRealCLM.integrable_comp (hk.continuous.integrable_of_hasCompactSupport hc)
  have hfi : Integrable (toC f) := Complex.ofRealCLM.integrable_comp hi
  have hw' : toC w.val =ᵐ[volume] toC (k ⋆ f) := hew.symm.fun_comp Complex.ofReal
  have hm' : toC (mask hK v.val) =ᵐ[volume] toC f := hm.fun_comp Complex.ofReal
  filter_upwards [embedding_ae _ (section_integrable ht hcc.isCompact.measure_ne_top w),
    embedding_ae _ (hi.congr hm.symm)] with ξ hwξ hmξ
  rw [hwξ,hmξ,Real.fourier_congr_ae hw',Real.fourier_congr_ae hm',hconv,
    Real.fourier_mul_convolution_eq hki hfi]

end Rough

end DrumProof.Grid.Frequency
