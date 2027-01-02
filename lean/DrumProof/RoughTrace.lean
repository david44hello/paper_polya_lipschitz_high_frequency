-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.Oscillation
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter
open scoped ENNReal InnerProductSpace FourierTransform

set_option autoImplicit false

namespace Rough
open LowBand

private theorem section_bessel {m : ℕ} {Z : Set (E m)} (hz : MeasurableSet Z)
    (hf : volume Z ≠ ⊤) {n : ℕ} (v : Fin n → sectionSpace hz)
    (hs : Short LinearMap.id v) (ξ : E m) :
    ∑ i, ‖𝓕 (toC (v i).val) ξ‖^2 ≤ vol Z := by
  have h (F : ℂ →L[ℝ] ℝ) :
      ∑ i, (F (𝓕 (toC (v i).val) ξ))^2 ≤ ‖component hz hf ξ F‖^2 := by
    refine le_trans (le_of_eq ?_) (bessel v (component hz hf ξ F) hs)
    apply Finset.sum_congr rfl
    intro i _
    rw [LinearMap.id_apply,real_inner_comm,component_pair]
  have hh := add_le_add (h Complex.reCLM) (h Complex.imCLM)
  rw [← Finset.sum_add_distrib,components_total] at hh
  simpa only [Complex.sq_norm,Complex.normSq_apply,Complex.reCLM_apply,Complex.imCLM_apply,
    ← sq] using hh

theorem multiplier_trace {m : ℕ} {Z : Set (E m)} (hz : MeasurableSet Z)
    (hf : volume Z ≠ ⊤) {s : E m → ℝ} (hn : ∀ ξ, 0 ≤ s ξ) (hi : Integrable s) :
    ∃ R : sectionSpace hz →ₗ[ℝ] FourierSpace m,
      (∀ v, ∀ᵐ ξ, ‖R v ξ‖^2 = s ξ * ‖fourierEmbedding m v.val ξ‖^2) ∧
      TraceBound ⊤ LinearMap.id R ((∫ ξ, s ξ) * vol Z) := by
  let J := (sectionMetric hz).J
  have he (v : sectionSpace hz) : ⇑(J v) =ᵐ[volume] 𝓕 (toC v.val) :=
    embedding_ae _ (section_integrable hz hf v)
  have hs (ξ : E m) (z : ℂ) : ‖√(s ξ) • z‖^2 = s ξ * ‖z‖^2 := by
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,sq_sqrt (hn ξ)]
  have hm (v : sectionSpace hz) : MemLp (fun ξ => √(s ξ) • J v ξ) 2 := by
    have ha : AEStronglyMeasurable (fun ξ => √(s ξ) • J v ξ) volume :=
      (continuous_sqrt.comp_aestronglyMeasurable hi.aestronglyMeasurable).smul
        (Lp.aestronglyMeasurable (J v))
    apply (memLp_two_iff_integrable_sq_norm ha).mpr
    refine (hi.mul_const ((∫ x, ‖toC v.val x‖)^2)).mono_nonneg (ha.norm.pow 2)
      (Eventually.of_forall fun _ => sq_nonneg _) ?_
    filter_upwards [he v] with ξ hξ
    rw [hs,hξ]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (Real.norm_fourier_le_integral_norm _ _) 2) (hn ξ)
  let R : sectionSpace hz →ₗ[ℝ] FourierSpace m :=
    { toFun := fun v => (hm v).toLp _
      map_add' := by
        intro v w
        apply Lp.ext
        grw [MemLp.coeFn_toLp,Lp.coeFn_add,MemLp.coeFn_toLp,MemLp.coeFn_toLp]
        rw [map_add]
        filter_upwards [Lp.coeFn_add (J v) (J w)] with ξ h
        rw [h,Pi.add_apply,Pi.add_apply,smul_add]
      map_smul' := by
        intro c v
        apply Lp.ext
        grw [MemLp.coeFn_toLp,Lp.coeFn_smul,MemLp.coeFn_toLp]
        rw [map_smul,RingHom.id_apply]
        filter_upwards [Lp.coeFn_smul c (J v)] with ξ h
        rw [h,Pi.smul_apply,Pi.smul_apply,smul_comm] }
  have hR (v : sectionSpace hz) : ∀ᵐ ξ, ‖R v ξ‖^2 = s ξ * ‖J v ξ‖^2 := by
    have h : ⇑(R v) =ᵐ[volume] fun ξ => √(s ξ) • J v ξ := (hm v).coeFn_toLp
    filter_upwards [h] with ξ hξ
    rw [hξ,hs]
  refine ⟨R,hR,?_⟩
  intro n v _ hv
  have hi' (i) := (Lp.memLp (R (v i))).norm.integrable_sq
  simp_rw [← norm_integral]
  rw [← integral_finsetSum _ (fun i _ => hi' i),← integral_mul_const]
  apply integral_mono_ae (integrable_finsetSum _ (fun i _ => hi' i)) (hi.mul_const _)
  filter_upwards [ae_all_iff.mpr (fun i => hR (v i)),ae_all_iff.mpr (fun i => he (v i))]
    with ξ h₁ h₂
  simp only [h₁,h₂,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (section_bessel hz hf v hv ξ) (hn ξ)

/-- The trace cost depends only on the squared modulus of the multiplier.
The phase of the prescribed output need not be measurable separately. -/
theorem trace {m : ℕ} {p : E m → ℂ}
    (hi : Integrable (fun ξ => weight (kin ξ) * ‖p ξ‖^2)) {δ : ℝ} (hd : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Z : Set (E m)} (hz : MeasurableSet Z), volume Z ≠ ⊤ →
      ∃ (n : ℕ) (A : sectionSpace hz →ₗ[ℝ] (Fin n → ℝ)), (n : ℝ) ≤ C * vol Z ∧
        ∀ v, A v = 0 → ∀ y : FourierSpace m,
          (∀ᵐ ξ, y ξ = (√(weight (kin ξ)) : ℂ) * p ξ * fourierEmbedding m v.val ξ) →
          ‖y‖ ≤ δ*‖v‖ := by
  let s := fun ξ => weight (kin ξ) * ‖p ξ‖^2
  have hn (ξ) : 0 ≤ s ξ := mul_nonneg (weight_nonneg _) (sq_nonneg _)
  refine ⟨max 1 ((∫ ξ, s ξ)/δ^2),lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro Z hz hf
  obtain ⟨R,hR,ht⟩ := multiplier_trace hz hf hn hi
  obtain ⟨n,hb,A,hA⟩ := ht.conditions hd
  refine ⟨n,A,?_,?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (vol_nonneg _))
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ (by positivity)).mpr hb
  intro v hv y hy
  refine le_trans ?_ (hA v Submodule.mem_top hv)
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [hy,hR v] with ξ h h'
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [h,h',norm_mul,norm_mul,mul_pow,mul_pow,Complex.norm_real,Real.norm_eq_abs,
    sq_abs,sq_sqrt (weight_nonneg _)]

end Rough

end DrumProof.Grid.Frequency
