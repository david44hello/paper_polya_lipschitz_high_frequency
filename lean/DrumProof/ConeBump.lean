-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.ConeData
public import DrumProof.ConeTarget
public import DrumProof.ConeBounds
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open MeasureTheory Real Filter Metric
open scoped InnerProductSpace FourierTransform Topology ContDiff

set_option autoImplicit false

namespace Cone
variable {m : ℕ} {v c : E m}

private theorem beta_norm_le (ξ : E m) : ‖(beta ξ : ℂ)‖ ≤ 1 + 2*π*‖ξ‖ := by
  obtain ⟨h₀,h₁⟩ := symbol_bounds ξ
  rw [Complex.norm_real,beta]
  apply (norm_sub_le _ _).trans
  rw [Real.norm_of_nonneg (pow_nonneg h₀ _),Real.norm_of_nonneg (sqrt_nonneg _)]
  refine add_le_add (pow_le_one₀ h₀ h₁) ?_
  have hh : high (kin ξ) ≤ kin ξ :=
    max_le (sub_le_self _ zero_le_one) (sq_nonneg _)
  exact (sqrt_le_sqrt hh).trans_eq (sqrt_sq (by positivity))

private theorem beta_schwartz_decays (g : SchwartzMap (E m) ℂ) :
    Decays (fun ξ => (beta ξ : ℂ) * g ξ) := by
  obtain ⟨C,_,hC⟩ := g.decay 2 0
  simp only [norm_iteratedFDeriv_zero] at hC
  have ht : Tendsto (fun ξ : E m => ‖ξ‖) (cocompact (E m)) atTop :=
    tendsto_norm_cocompact_atTop
  have hd : Tendsto (fun ξ : E m => C / ‖ξ‖) (cocompact (E m)) (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  have hl : Tendsto (fun ξ => ‖g ξ‖ + 2*π*(C / ‖ξ‖)) (cocompact (E m)) (𝓝 0) := by
    simpa using g.tendsto_cocompact.norm.add (hd.const_mul (2*π))
  refine squeeze_zero_norm' ?_ hl
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with ξ hξ
  have hg : ‖ξ‖ * ‖g ξ‖ ≤ C / ‖ξ‖ := by
    rw [le_div_iff₀' hξ,← mul_assoc,← sq]
    exact hC ξ
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_right (beta_norm_le ξ) (norm_nonneg _)).trans ?_
  rw [add_mul,one_mul,mul_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hg (by positivity))

private theorem bump_norm (b : ContDiffBump c) (x : E m) :
    ‖toC (b.normed volume) x‖ = b.normed volume x := by
  rw [toC,Complex.norm_real,Real.norm_of_nonneg (b.nonneg_normed x)]

private theorem bump_fourier_sub_one (b : ContDiffBump c) {R : ℝ}
    (hR : ∀ x, b.normed volume x ≠ 0 → ‖x‖ < R) (ξ : E m) :
    ‖𝓕 (toC (b.normed volume)) ξ - 1‖ ≤ R * (2*π*‖ξ‖) := by
  have hi : Integrable (toC (b.normed volume)) :=
    Complex.ofRealCLM.integrable_comp b.integrable_normed
  have h₁ : ∫ x, toC (b.normed volume) x = 1 := by
    simp only [toC,integral_complex_ofReal,b.integral_normed,Complex.ofReal_one]
  rw [norm_sub_rev,← h₁,Real.fourier_eq,
    ← integral_sub hi ((Real.fourierIntegral_convergent_iff ξ).2 hi)]
  apply (norm_integral_le_of_norm_le
    (b.integrable_normed.const_mul (R * (2*π*‖ξ‖))) _).trans_eq
  · rw [integral_const_mul,b.integral_normed,mul_one]
  filter_upwards with x
  by_cases hx : b.normed volume x = 0
  · simp [toC,hx]
  have hk := b.nonneg_normed (μ := volume) x
  have hp := Translation.phase_le x ξ (toC (b.normed volume) x)
  rw [kin,bump_norm,← mul_pow,← mul_pow,← mul_assoc] at hp
  exact (le_of_sq_le_sq hp (by positivity)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hR x hx).le (by positivity)) hk)

/-- Normalized bumps approaching the origin from the negative half-space. -/
theorem bumps (hv : ‖v‖ = 1) :
    ∃ k : ℕ → E m → ℝ, (∀ j, Integrable (k j) ∧
      (∃ L ρ : ℝ, 0 < L ∧ 0 < ρ ∧ ∀ x, k j x ≠ 0 → ‖x‖ < L ∧ ⟪x,v⟫_ℝ < -ρ) ∧
      (∀ ξ, ‖𝓕 (toC (k j)) ξ‖ ≤ 1) ∧
      Decays (fun ξ => (beta ξ : ℂ) * 𝓕 (toC (k j)) ξ)) ∧
      ∀ ξ : E m, Tendsto (fun p : ℕ × E m => 𝓕 (toC (k p.1)) p.2)
        (atTop ×ˢ 𝓝 ξ) (𝓝 1) := by
  let a (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  have ha (j : ℕ) : 0 < a j := by unfold a; positivity
  let b (j : ℕ) : ContDiffBump (-(2*a j) • v) :=
    ⟨a j / 2,a j,half_pos (ha j),half_lt_self (ha j)⟩
  have hs (j : ℕ) (x : E m) (hx : (b j).normed volume x ≠ 0) :
      ‖x‖ < 3*a j ∧ ⟪x,v⟫_ℝ < -a j := by
    have hd : ‖x - (-(2*a j) • v)‖ < a j := by
      rw [← dist_eq_norm]
      exact ((b j).support_normed_eq (μ := volume)).subset (Function.mem_support.mpr hx)
    constructor
    · have h := norm_add_le (x - (-(2*a j) • v)) (-(2*a j) • v)
      rw [sub_add_cancel,norm_smul,hv,mul_one,Real.norm_eq_abs,abs_neg,
        abs_of_pos (mul_pos zero_lt_two (ha j))] at h
      linarith only [h,hd]
    · have h := real_inner_le_norm (x - (-(2*a j) • v)) v
      rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hv,one_pow,
        mul_one,mul_one] at h
      linarith only [h,hd]
  refine ⟨fun j => (b j).normed volume,fun j => ⟨(b j).integrable_normed,
    ⟨3*a j,a j,mul_pos (by norm_num) (ha j),ha j,hs j⟩,?_,?_⟩,fun ξ => ?_⟩
  · intro ξ
    apply (Real.norm_fourier_le_integral_norm _ _).trans_eq
    simp only [bump_norm,(b j).integral_normed]
  · have hc : HasCompactSupport (toC ((b j).normed volume)) :=
      (b j).hasCompactSupport_normed.comp_left (g := Complex.ofRealCLM) (map_zero _)
    have hd : ContDiff ℝ ∞ (toC ((b j).normed volume)) :=
      Complex.ofRealCLM.contDiff.comp (b j).contDiff_normed
    have h := beta_schwartz_decays (𝓕 (hc.toSchwartzMap hd))
    rw [SchwartzMap.fourier_coe] at h
    exact h
  have ht : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hy : Tendsto (fun p : ℕ × E m => p.2) (atTop ×ˢ 𝓝 ξ) (𝓝 ξ) := tendsto_snd
  have hl : Tendsto (fun p : ℕ × E m => 3*a p.1 * (2*π*‖p.2‖))
      (atTop ×ˢ 𝓝 ξ) (𝓝 0) := by
    simpa using ((ht.comp tendsto_fst).const_mul 3).mul (hy.norm.const_mul (2*π))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun p => bump_fourier_sub_one (b p.1) (fun x hx => (hs p.1 x hx).1) p.2) hl

end Cone

end DrumProof.Grid.Frequency
