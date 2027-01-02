-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.ConeData
public import DrumProof.LocalTests
public import DrumProof.PacketLaplacian
public import DrumProof.LocalKernel
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Convolution

set_option autoImplicit false

namespace Cone

variable {m : ℕ}

private theorem beta_weight (ξ : E m) :
    beta ξ * √(weight (kin ξ)) = 1-kin ξ := by
  rw [beta,weight,← sq_sub (kin ξ)]
  rcases le_total (kin ξ) 1 with h|h
  · have hh : high (kin ξ) = 0 := max_eq_right (sub_nonpos.mpr h)
    rw [hh,sqrt_zero,sub_zero,add_zero,sub_zero,← symbol_sq ξ,sqrt_sq (symbol_bounds ξ).1]
    ring
  have hf : f (kin ξ) = 0 := by rw [f,max_eq_right (sub_nonpos.mpr h),sqrt_zero]
  have hh : 0 ≤ high (kin ξ) := le_max_right _ _
  rw [symbol,hf,sqrt_zero,zero_pow (by decide : 3 ≠ 0),zero_add,zero_pow two_ne_zero,
    zero_sub,neg_mul,← sq,sq_sqrt hh,zero_sub]

/-- A continuous compactly supported convolution can be identified in L² by its
ordinary Fourier transform. -/
private theorem eq_of_fourier_compact {u : RealSpace m} {F : E m → ℂ}
    (hc : Continuous F) (hs : HasCompactSupport F)
    (he : ⇑(fourierEmbedding m u) =ᵐ[volume] 𝓕 F) : toC u =ᵐ[volume] F := by
  have h₂ : MemLp F 2 := hc.memLp_of_hasCompactSupport hs
  have h : Complex.ofRealCLM.compLp u = h₂.toLp F := by
    apply (Lp.fourierTransformₗᵢ (E m) ℂ).injective
    exact Lp.ext (he.trans (toLp_fourier_ae_core (hc.integrable_of_hasCompactSupport hs) h₂).symm)
  refine (Complex.ofRealCLM.coeFn_compLp' u).symm.trans ?_
  rw [h]
  exact h₂.coeFn_toLp

/-- The test acts on the weighted signal by convolving the kernel with the
packet of a core representative. Its support therefore obeys the same margin. -/
theorem test_support {k : E m → ℝ} (hi : Integrable k) {p : E m → ℂ} (hp : Local.Symbol p)
    (he : ∀ ξ, p ξ = (beta ξ : ℂ) * 𝓕 (toC k) ξ) {v : E m} {L ρ : ℝ}
    (hk : ∀ x, k x ≠ 0 → ‖x‖ < L ∧ ⟪x,v⟫_ℝ < -ρ)
    {S : Set (E m)} (hS : MeasurableSet S) (hf : volume S ≠ ⊤)
    {u : sectionSpace hS} (hu : u ∈ core hS) {g : RealSpace m} (hg : Local.Signal u.val g) :
    Local.Quiet S L ρ v (Local.op p hp g) := by
  obtain ⟨w,hw,hu⟩ := hu
  have ht := packet_test hw
  have hc : HasCompactSupport k := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : E m) L) fun x hx => ?_
    exact by_contra fun h => hx (mem_closedBall_zero_iff.mpr (hk x h).1.le)
  have hi' : Integrable (toC k) := Complex.ofRealCLM.integrable_comp hi
  have hs : HasCompactSupport (toC (packetFn w)) :=
    ht.2.1.comp_left (g := Complex.ofRealCLM) (map_zero _)
  have hconv : toC (Local.op p hp g) =ᵐ[volume]
      toC k ⋆[ContinuousLinearMap.mul ℂ ℂ] toC (packetFn w) := by
    apply eq_of_fourier_compact
    · exact hs.continuous_convolution_right _ hi'.locallyIntegrable
        (Complex.continuous_ofReal.comp ht.1.continuous)
    · exact (hc.comp_left (g := Complex.ofRealCLM) (map_zero _)).convolution _ hs
    have hw' : toC u.val =ᵐ[volume] toC w := hu.symm.fun_comp Complex.ofReal
    filter_upwards [Local.op_ae hp g,hg,embedding_ae _ (section_integrable hS hf u)]
      with ξ hop hg' hu'
    rw [hop,he,hg',hu',Real.fourier_congr_ae hw',
      Real.fourier_mul_convolution_eq hi' (toC_integrable ht),packet_fourier hw,
      ← beta_weight ξ,Complex.real_smul,Complex.real_smul,Complex.ofReal_mul]
    ring
  filter_upwards [hconv] with y hy
  intro h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_zero]
  refine hy.trans ?_
  rw [convolution_mul]
  apply integral_eq_zero_of_ae
  filter_upwards with z
  by_cases hz : k z = 0
  · simp [toC,hz]
  obtain ⟨hd,ha⟩ := hk z hz
  have hzero : packetFn w (y-z) = 0 := by
    by_contra hn
    have hmem := ht.2.2 (subset_tsupport _ (Function.mem_support.mpr hn))
    have hdist : dist (y-z) y < L := by rw [dist_comm,dist_eq_norm,sub_sub_cancel]; exact hd
    have hle := h (y-z) hmem hdist
    rw [sub_right_comm,sub_self,zero_sub,inner_neg_left,neg_le] at hle
    exact ha.not_ge hle
  simp [toC,hzero]

end Cone

end DrumProof.Grid.Frequency
