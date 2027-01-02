-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.LocalSymbol
public import DrumProof.LocalMean
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open MeasureTheory Filter
open scoped FourierTransform ComplexConjugate Topology

set_option autoImplicit false

namespace Local

variable {m : ℕ} {p : E m → ℂ}

-- Cut off in frequency space before smoothing, so the approximation is Schwartz.
private theorem schwartz_approx (hp : Continuous p) (ht : Tendsto p (cocompact (E m)) (𝓝 0))
    {δ : ℝ} (hd : 0 < δ) :
    ∃ q : SchwartzMap (E m) ℂ, ∀ ξ, ‖p ξ - q ξ‖ ≤ δ := by
  have ht' : ∀ᶠ ξ in cocompact (E m), ‖p ξ‖ < δ/2 :=
    ht.norm.eventually (gt_mem_nhds (by simpa using half_pos hd))
  obtain ⟨K,hK,hsmall⟩ := mem_cocompact.mp ht'
  obtain ⟨χ,hχ,-,hs,hb⟩ :=
    exists_continuous_one_zero_of_isCompact hK isClosed_empty (Set.disjoint_empty K)
  let f : E m → ℂ := fun ξ => χ ξ • p ξ
  have hf : Continuous f := χ.continuous.smul hp
  have hfs : HasCompactSupport f := hs.smul_right
  have hcut (ξ : E m) : ‖p ξ - f ξ‖ ≤ δ/2 := by
    by_cases hξ : ξ ∈ K
    · have he : χ ξ = 1 := hχ hξ
      simpa [f,he] using (half_pos hd).le
    have he : p ξ - f ξ = (1 - χ ξ) • p ξ := by rw [sub_smul,one_smul]
    rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (hb ξ).2)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (hb ξ).1)).trans
      (le_of_lt (hsmall hξ))
  obtain ⟨q,hq,he,hsub⟩ := hf.exists_contDiff_approx ⊤ (ε := fun _ => δ/2)
    continuous_const (fun _ => half_pos hd)
  refine ⟨(hfs.mono hsub).toSchwartzMap hq,fun ξ => ?_⟩
  have hq' : ‖f ξ - q ξ‖ ≤ δ/2 := by simpa [dist_eq_norm_sub'] using (he ξ).le
  exact (norm_sub_le_norm_sub_add_norm_sub (p ξ) (f ξ) (q ξ)).trans
    ((add_le_add (hcut ξ) hq').trans_eq (add_halves δ))

private theorem fourier_sub_bound {f g : E m → ℂ} (hf : Integrable f) (hg : Integrable g)
    (ξ : E m) : ‖𝓕 f ξ - 𝓕 g ξ‖ ≤ ∫ x, ‖f x - g x‖ := by
  have he : 𝓕 (f - g) ξ = 𝓕 f ξ - 𝓕 g ξ := by
    simp only [Real.fourier_eq,Pi.sub_apply,smul_sub]
    exact integral_sub ((Real.fourierIntegral_convergent_iff ξ).2 hf)
      ((Real.fourierIntegral_convergent_iff ξ).2 hg)
  rw [← he]
  exact Real.norm_fourier_le_integral_norm _ _

-- Real projection averages the transform with its conjugate reflection.
private theorem fourier_real_part {g : E m → ℂ} (hg : Integrable g) (ξ : E m) :
    2 * 𝓕 (toC fun x => (g x).re) ξ = 𝓕 g ξ + conj (𝓕 g (-ξ)) := by
  let c : E m → ℂ := fun x => conj (g x)
  have hc : Integrable c := (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp hg
  have he : 𝓕 c ξ = conj (𝓕 g (-ξ)) := by
    rw [Real.fourier_eq',Real.fourier_eq',← integral_conj]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    simp [c,inner_neg_right,smul_eq_mul,← Complex.exp_conj,map_ofNat]
  rw [← he,Real.fourier_eq,Real.fourier_eq,Real.fourier_eq,← integral_const_mul,
    ← integral_add ((Real.fourierIntegral_convergent_iff ξ).2 hg)
      ((Real.fourierIntegral_convergent_iff ξ).2 hc)]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  dsimp only
  rw [← smul_add,show g x + c x = 2 * ((g x).re : ℂ) from RCLike.add_conj (g x)]
  simp only [toC,Circle.smul_def,smul_eq_mul]
  ring

/-- A symbol vanishing at infinity is uniformly approximated by Fourier transforms
of real, compactly supported integrable kernels. -/
theorem kernel_density (hp : Symbol p) (ht : Tendsto p (cocompact (E m)) (𝓝 0))
    {δ : ℝ} (hd : 0 < δ) :
    ∃ k : E m → ℝ, Integrable k ∧ HasCompactSupport k ∧
      ∀ ξ, ‖p ξ - 𝓕 (toC k) ξ‖ ≤ δ := by
  obtain ⟨q,hq⟩ := schwartz_approx hp.continuous ht (half_pos hd)
  let f : SchwartzMap (E m) ℂ := 𝓕⁻ q
  have hf : Integrable f := f.integrable
  have hinv (ξ : E m) : 𝓕 (f : E m → ℂ) ξ = q ξ := by
    rw [← SchwartzMap.fourier_coe]
    exact DFunLike.congr_fun (FourierTransform.fourier_fourierInv_eq q) ξ
  obtain ⟨g,hs,he,-,hg⟩ := hf.exists_hasCompactSupport_integral_sub_le (half_pos hd)
  have happrox (ξ : E m) : ‖p ξ - 𝓕 g ξ‖ ≤ δ := by
    have h := (fourier_sub_bound hf hg ξ).trans he
    rw [hinv] at h
    exact (norm_sub_le_norm_sub_add_norm_sub _ (q ξ) _).trans
      ((add_le_add (hq ξ) h).trans_eq (add_halves δ))
  refine ⟨fun x => (g x).re,hg.re,hs.comp_left (g := Complex.reCLM) (map_zero _),fun ξ => ?_⟩
  have hneg : ‖p ξ - conj (𝓕 g (-ξ))‖ ≤ δ := by
    rw [← Complex.norm_conj,map_sub,starRingEnd_self_apply,← hp.real]
    exact happrox (-ξ)
  have h := (norm_add_le _ _).trans (add_le_add (happrox ξ) hneg)
  rw [sub_add_sub_comm,← two_mul,← fourier_real_part hg,← mul_sub,norm_mul,
    Complex.norm_ofNat] at h
  linarith only [h]

end Local

end DrumProof.Grid.Frequency
