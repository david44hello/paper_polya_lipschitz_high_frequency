-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.ConeData
public import DrumProof.ConeTarget
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open MeasureTheory Filter
open scoped InnerProductSpace FourierTransform ComplexConjugate

set_option autoImplicit false

namespace Cone

variable {m : ℕ} {p : E m → ℂ} {v : E m}

private theorem fourier_add {f g : E m → ℂ} (hf : Integrable f) (hg : Integrable g)
    (ξ : E m) : 𝓕 (f+g) ξ = 𝓕 f ξ + 𝓕 g ξ :=
  congrFun (VectorFourier.fourierIntegral_add (L := innerₗ (E m))
    Real.continuous_fourierChar continuous_inner hf hg) ξ

private theorem fourier_smul (c : ℂ) (f : E m → ℂ) (ξ : E m) :
    𝓕 (c • f) ξ = c * 𝓕 f ξ :=
  congrFun (VectorFourier.fourierIntegral_const_smul Real.fourierChar volume
    (innerₗ (E m)) f c) ξ

-- Splitting into real kernels lets us use the real translation and reflection formulas.
private theorem fourier_parts {g : E m → ℂ} (hg : Integrable g) (ξ : E m) :
    𝓕 g ξ = 𝓕 (toC fun x => (g x).re) ξ + Complex.I * 𝓕 (toC fun x => (g x).im) ξ := by
  have hr : Integrable (toC fun x => (g x).re) := Complex.ofRealCLM.integrable_comp hg.re
  have hi : Integrable (toC fun x => (g x).im) := Complex.ofRealCLM.integrable_comp hg.im
  rw [← fourier_smul,← fourier_add hr (hi.smul Complex.I)]
  apply congrArg (fun f : E m → ℂ => 𝓕 f ξ)
  funext x
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,toC,mul_comm Complex.I,Complex.re_add_im]

/-- Acting by a past polynomial may enlarge the radius but preserves the strict margin. -/
private theorem Past.complex_kernel (hp : Past v p) {k : E m → ℂ} (hi : Integrable k)
    {L ρ : ℝ} (hL : 0 < L) (hk : ∀ x, k x ≠ 0 → ‖x‖ < L ∧ ⟪x,v⟫_ℝ < -ρ) :
    ∃ (f : E m → ℂ) (R : ℝ), 0 < R ∧ Integrable f ∧
      (∀ x, f x ≠ 0 → ‖x‖ < R ∧ ⟪x,v⟫_ℝ < -ρ) ∧ ∀ ξ, 𝓕 f ξ = p ξ * 𝓕 k ξ := by
  induction hp generalizing k L with
  | const c =>
    refine ⟨c • k,L,hL,hi.smul c,fun x hx => hk x ?_,fourier_smul c k⟩
    exact fun h => hx (by simp [h])
  | single y hy =>
    have hi' : Integrable (fun x => k (x-y)) :=
      (measurePreserving_sub_right volume y).integrable_comp_of_integrable hi
    refine ⟨_,L+‖y‖,add_pos_of_pos_of_nonneg hL (norm_nonneg _),hi',?_,fun ξ => ?_⟩
    · intro x hx
      obtain ⟨hd,ha⟩ := hk (x-y) hx
      have hn := norm_add_le (x-y) y
      rw [sub_add_cancel] at hn
      rw [inner_sub_left] at ha
      exact ⟨hn.trans_lt (add_lt_add_of_lt_of_le hd le_rfl),
        (sub_lt_iff_lt_add.mp ha).trans_le (add_le_of_nonpos_right hy)⟩
    rw [fourier_parts hi' ξ,fourier_parts hi ξ,
      Translation.translate_fourier (fun x => (k x).re) y ξ,
      Translation.translate_fourier (fun x => (k x).im) y ξ]
    simp only [tone,Circle.smul_def,smul_eq_mul]
    ring
  | add _ _ ihp ihq =>
    obtain ⟨f,R,hR,hf,hs,he⟩ := ihp hi hL hk
    obtain ⟨g,S,_,hg,ht,hd⟩ := ihq hi hL hk
    refine ⟨f+g,max R S,hR.trans_le (le_max_left _ _),hf.add hg,?_,fun ξ => ?_⟩
    · intro x hx
      by_cases h : f x = 0
      · obtain ⟨hn,ha⟩ := ht x (by simpa [h] using hx)
        exact ⟨hn.trans_le (le_max_right _ _),ha⟩
      obtain ⟨hn,ha⟩ := hs x h
      exact ⟨hn.trans_le (le_max_left _ _),ha⟩
    rw [fourier_add hf hg,he,hd,add_mul]
  | mul _ _ ihp ihq =>
    obtain ⟨g,S,hS,hg,ht,hd⟩ := ihq hi hL hk
    obtain ⟨f,R,hR,hf,hs,he⟩ := ihp hg hS ht
    refine ⟨f,R,hR,hf,hs,fun ξ => ?_⟩
    rw [he,hd,mul_assoc]

private theorem fourier_toC_neg (u : E m → ℝ) (ξ : E m) :
    conj (𝓕 (toC u) (-ξ)) = 𝓕 (toC u) ξ := by
  rw [Real.fourier_eq',Real.fourier_eq',← integral_conj]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  simp [toC,inner_neg_right,smul_eq_mul,← Complex.exp_conj,map_ofNat]

/-- Taking the real part of the translated kernel averages the multiplier with its mirror. -/
theorem Past.kernel (hp : Past v p) {k : E m → ℝ} (hi : Integrable k)
    {L ρ : ℝ} (hL : 0 < L) (hk : ∀ x, k x ≠ 0 → ‖x‖ < L ∧ ⟪x,v⟫_ℝ < -ρ) :
    ∃ (f : E m → ℝ) (R : ℝ), 0 < R ∧ Integrable f ∧
      (∀ x, f x ≠ 0 → ‖x‖ < R ∧ ⟪x,v⟫_ℝ < -ρ) ∧
      ∀ ξ, 𝓕 (toC f) ξ = ((p ξ + mirror p ξ)/2) * 𝓕 (toC k) ξ := by
  have hi' : Integrable (toC k) := Complex.ofRealCLM.integrable_comp hi
  obtain ⟨g,R,hR,hg,hs,he⟩ := hp.complex_kernel hi' hL
    (fun x hx => hk x (by simpa [toC] using hx))
  refine ⟨fun x => (g x).re,R,hR,hg.re,fun x hx => hs x ?_,fun ξ => ?_⟩
  · exact fun h => hx (by simp [h])
  calc
    _ = (𝓕 g ξ + conj (𝓕 g (-ξ))) / 2 := by
      rw [fourier_parts hg ξ,fourier_parts hg (-ξ),map_add,map_mul,Complex.conj_I,
        fourier_toC_neg,fourier_toC_neg]
      ring
    _ = _ := by
      rw [he,he,map_mul,fourier_toC_neg,mirror]
      ring

end Cone

end DrumProof.Grid.Frequency
