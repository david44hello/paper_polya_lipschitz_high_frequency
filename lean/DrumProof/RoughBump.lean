-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.FrequencyForm
public import DrumProof.SobolevShift
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open MeasureTheory Real Filter Metric
open scoped FourierTransform ContDiff

set_option autoImplicit false

namespace Rough
variable {m : ℕ}

private theorem bump_norm (b : ContDiffBump (0 : E m)) (x : E m) :
    ‖toC (b.normed volume) x‖ = b.normed volume x := by
  rw [toC,Complex.norm_real,Real.norm_of_nonneg (b.nonneg_normed x)]

private theorem bump_fourier_sub_one (b : ContDiffBump (0 : E m)) {s : ℝ}
    (hs : ∀ x, b.normed volume x ≠ 0 → ‖x‖ < s) (ξ : E m) (hξ : kin ξ ≤ 1) :
    ‖𝓕 (toC (b.normed volume)) ξ - 1‖ ≤ s := by
  have hi : Integrable (toC (b.normed volume)) :=
    Complex.ofRealCLM.integrable_comp b.integrable_normed
  have h₁ : ∫ x, toC (b.normed volume) x = 1 := by
    simp only [toC,integral_complex_ofReal,b.integral_normed,Complex.ofReal_one]
  rw [norm_sub_rev,← h₁,Real.fourier_eq,
    ← integral_sub hi ((Real.fourierIntegral_convergent_iff ξ).2 hi)]
  apply (norm_integral_le_of_norm_le (b.integrable_normed.const_mul s) _).trans_eq
  · rw [integral_const_mul,b.integral_normed,mul_one]
  filter_upwards with x
  by_cases hx : b.normed volume x = 0
  · simp [toC,hx]
  have hk := b.nonneg_normed (μ := volume) x
  have hp := Translation.phase_le x ξ (toC (b.normed volume) x)
  rw [bump_norm] at hp
  have h := hp.trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (sq_nonneg _) hξ) (sq_nonneg _))
  rw [← mul_pow] at h
  exact (le_of_sq_le_sq h (mul_nonneg (norm_nonneg _) hk)).trans
    (mul_le_mul_of_nonneg_right (hs x hx).le hk)

private theorem weighted_integrable {k : E m → ℝ} (hk : k ∈ testFunctions Set.univ) :
    Integrable (fun ξ : E m => weight (kin ξ) * ‖𝓕 (toC k) ξ‖^2) := by
  have hi := (mass_eq_fourier hk).1
  have hm : Measurable (fun ξ : E m => weight (kin ξ)) := by unfold weight f high kin; fun_prop
  apply (hi.add (energy_eq_fourier hk).1).mono_nonneg
  · exact hm.aestronglyMeasurable.mul hi.aestronglyMeasurable
  · exact Eventually.of_forall fun _ =>
      mul_nonneg (add_nonneg (sqrt_nonneg _) (le_max_right _ _)) (sq_nonneg _)
  filter_upwards with ξ
  have hξ : 0 ≤ kin ξ := sq_nonneg _
  have hf : f (kin ξ) ≤ 1 := by
    simpa only [f,sqrt_one] using sqrt_le_sqrt (max_le (sub_le_self (1:ℝ) hξ) zero_le_one)
  have hh : high (kin ξ) ≤ kin ξ := max_le (sub_le_self _ zero_le_one) hξ
  rw [Pi.add_apply,← one_add_mul]
  exact mul_le_mul_of_nonneg_right (add_le_add hf hh) (sq_nonneg _)

/-- A normalized smooth bump at the origin approximates one on the unit kinetic band. -/
theorem bump (m : ℕ) {s : ℝ} (hs : 0 < s) :
    ∃ k : E m → ℝ, ContDiff ℝ ∞ k ∧ HasCompactSupport k ∧
      (∀ x, k x ≠ 0 → ‖x‖ < s) ∧
      (∀ ξ, ‖𝓕 (toC k) ξ‖ ≤ 1) ∧
      (∀ ξ, kin ξ ≤ 1 → ‖𝓕 (toC k) ξ - 1‖ ≤ s) ∧
      Integrable (fun ξ : E m => weight (kin ξ) * ‖𝓕 (toC k) ξ‖^2) := by
  let b : ContDiffBump (0 : E m) := ⟨s/2,s,half_pos hs,half_lt_self hs⟩
  have hb (x : E m) (hx : b.normed volume x ≠ 0) : ‖x‖ < s :=
    mem_ball_zero_iff.mp ((b.support_normed_eq (μ := volume)).subset (Function.mem_support.mpr hx))
  refine ⟨b.normed volume,b.contDiff_normed,b.hasCompactSupport_normed,hb,?_,
    bump_fourier_sub_one b hb,weighted_integrable
      ⟨b.contDiff_normed,b.hasCompactSupport_normed,Set.subset_univ _⟩⟩
  intro ξ
  apply (Real.norm_fourier_le_integral_norm _ _).trans_eq
  simp only [bump_norm,b.integral_normed]

end Rough

end DrumProof.Grid.Frequency
