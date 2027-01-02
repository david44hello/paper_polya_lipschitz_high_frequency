-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.LocalSymbol
public import DrumProof.LocalMean
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Filter Metric
open scoped ENNReal FourierTransform Convolution

set_option autoImplicit false

namespace Local

variable {m : ℕ} {k : E m → ℝ}

/-- Test against inverse Fourier transforms of smooth compactly supported functions
to identify an L² signal with an integrable function having the same transform. -/
private theorem eq_of_fourier_ae {v : FourierSpace m} {f : E m → ℂ} (hf : Integrable f)
    (he : ⇑(𝓕 v : FourierSpace m) =ᵐ[volume] 𝓕 f) : ⇑v =ᵐ[volume] f := by
  refine ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp v).locallyIntegrable one_le_two) hf.locallyIntegrable ?_
  intro g hg hs
  let G : SchwartzMap (E m) ℂ :=
    (hs.comp_left (g := Complex.ofRealCLM) (map_zero _)).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hg)
  have hG : ∀ x, G x = (g x : ℂ) := fun _ => rfl
  let H : SchwartzMap (E m) ℂ := 𝓕⁻ G
  have hH : 𝓕 H = G := FourierTransform.fourier_fourierInv_eq G
  have h := DFunLike.congr_fun (Lp.fourier_toTemperedDistribution_eq v) H
  rw [TemperedDistribution.fourier_apply,hH,Lp.toTemperedDistribution_apply,
    Lp.toTemperedDistribution_apply] at h
  have hflip : ∫ x, G x • f x = ∫ ξ, H ξ • 𝓕 f ξ := by
    rw [← hH]
    have h' := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ (E m))
      (μ := (volume : Measure (E m))) (ν := (volume : Measure (E m)))
      Real.continuous_fourierChar continuous_inner H.integrable hf
    rw [flip_innerₗ] at h'
    exact h'
  have hξ : ∫ ξ, H ξ • (𝓕 v : FourierSpace m) ξ = ∫ ξ, H ξ • 𝓕 f ξ := by
    apply integral_congr_ae
    filter_upwards [he] with ξ hξ
    rw [hξ]
  simpa only [hG,Complex.real_smul,smul_eq_mul] using h.trans (hξ.trans hflip.symm)

/-- Use an explicit representative of the input so that window restrictions
can be evaluated pointwise in the convolution. -/
private theorem kernel_apply_ae (hi : Integrable k) (hk : Symbol (𝓕 (toC k)))
    {u : RealSpace m} {f : E m → ℝ} (hf : Integrable f) (hu : ⇑u =ᵐ[volume] f) :
    ∀ᵐ y, (op _ hk u y : ℂ) = ∫ z, (k z : ℂ) * (f (y-z) : ℂ) := by
  have hi' : Integrable (toC k) := Complex.ofRealCLM.integrable_comp hi
  have hf' : Integrable (toC f) := Complex.ofRealCLM.integrable_comp hf
  have he : ⇑(fourierEmbedding m (op _ hk u)) =ᵐ[volume]
      𝓕 (toC k ⋆[ContinuousLinearMap.mul ℂ ℂ] toC f) := by
    have huf : toC u =ᵐ[volume] toC f := hu.fun_comp Complex.ofReal
    filter_upwards [op_ae hk u,embedding_ae u (hf.congr hu.symm)] with ξ h h'
    rw [h,h',Real.fourier_congr_ae huf,Real.fourier_mul_convolution_eq hi' hf']
  exact (Complex.ofRealCLM.coeFn_compLp' (op _ hk u)).symm.trans
    (eq_of_fourier_ae (v := Complex.ofRealCLM.compLp (op _ hk u))
      (hi'.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hf') he)

/-- A compactly supported convolution kernel gives a multiplier of finite range. -/
theorem kernel_range (hi : Integrable k) (hc : HasCompactSupport k)
    (hk : Symbol (𝓕 (toC k))) : ∃ a : ℝ, 0 < a ∧ Range (op _ hk) a := by
  obtain ⟨a,ha,hs⟩ := hc.isCompact.isBounded.subset_ball_lt 0 (0 : E m)
  have hd (y z : E m) (hz : k z ≠ 0) : dist y (y-z) < a := by
    rw [dist_eq_norm,sub_sub_cancel]
    exact mem_ball_zero_iff.mp (hs (subset_tsupport k hz))
  refine ⟨a,ha,?_⟩
  intro u x R _
  have hb {y w : E m} (hy : y ∈ ball x R) (hw : dist y w < a) : w ∈ ball x (R+a) :=
    mem_ball'.mpr ((dist_triangle x y w).trans_lt (add_lt_add (mem_ball'.mp hy) hw))
  let T := op _ hk
  apply DenseRange.induction_on (p := fun v : RealSpace m =>
      cut x R (T (cut x (R+a) v)) = cut x R (T v) ∧
      cut x (R+a) (T (cut x R v)) = T (cut x R v))
    (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) u
  · exact IsClosed.inter (isClosed_eq (by fun_prop) (by fun_prop))
      (isClosed_eq (by fun_prop) (by fun_prop))
  intro g
  simp only [SchwartzMap.toLpCLM_apply]
  let v : RealSpace m := g.toLp 2
  have hv : Integrable v := g.integrable.congr (g.coeFn_toLp two_ne_zero volume).symm
  have hm (r : ℝ) (w : RealSpace m) : ⇑(cut x r w) =ᵐ[volume] (ball x r).indicator w :=
    mask_ae measurableSet_ball w
  have hcut (r : ℝ) := kernel_apply_ae hi hk (hv.indicator measurableSet_ball) (hm r v)
  constructor
  · apply Lp.ext
    filter_upwards [hm R (T (cut x (R+a) v)),hm R (T v),hcut (R+a),
      kernel_apply_ae (u := v) hi hk hv EventuallyEq.rfl] with y h₁ h₂ h₃ h₄
    rw [h₁,h₂]
    by_cases hy : y ∈ ball x R
    · rw [indicator_of_mem hy,indicator_of_mem hy]
      apply Complex.ofReal_injective
      rw [h₃,h₄]
      apply integral_congr_ae
      filter_upwards with z
      by_cases hz : k z = 0
      · simp [hz]
      rw [indicator_of_mem (hb hy (hd y z hz))]
    rw [indicator_of_notMem hy,indicator_of_notMem hy]
  · apply Lp.ext
    filter_upwards [hm (R+a) (T (cut x R v)),hcut R] with y h₁ h₂
    rw [h₁]
    by_cases hy : y ∈ ball x (R+a)
    · rw [indicator_of_mem hy]
    rw [indicator_of_notMem hy]
    apply Complex.ofReal_injective
    rw [Complex.ofReal_zero,h₂]
    symm
    apply integral_eq_zero_of_ae
    filter_upwards with z
    by_cases hz : k z = 0
    · simp [hz]
    have hout : y-z ∉ ball x R := fun h => hy (hb h ((dist_comm _ _).trans_lt (hd y z hz)))
    simp [hout]

end Local

end DrumProof.Grid.Frequency
