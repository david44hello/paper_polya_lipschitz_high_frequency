-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.LayerCover
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Metric
open scoped ENNReal

variable {m : ℕ} {D U A : Set (E m)} {τ : ℝ}

theorem cap_le_norm_sq (x : FourierSpace m) : cap x ≤ ‖x‖^2 := by
  rw [← norm_integral]
  exact integral_mono (cap_integrable x) (Lp.memLp x).norm.integrable_sq
    (fun _ => mul_le_of_le_one_left (sq_nonneg _) (min_le_left _ _))

/-- Localize the free multiplier on the output strip. At tolerance τ² the
half-radius in `near_volume` still fits inside the prescribed buffer. -/
theorem near_free (hD : MeasurableSet D) (hU : MeasurableSet U) (hm : 1 ≤ m)
    (ht : 0 < τ) (ht' : τ ≤ 1/2) (_hA : MeasurableSet A) (hf : volume A ≠ ⊤)
    (hs : ∀ y ∈ U, ball y (1+|log τ|) ⊆ A) :
    ∃ k : ℕ, k ≤ nearConstant m * vol A ∧ ∃ L : sectionSpace hD →ₗ[ℝ] (Fin k → ℝ),
      ∀ x, L x = 0 →
        ‖(sectionMetric hU).Q ((sectionMetric hD).free ((sectionMetric hD).J x))‖ ≤ τ*‖x‖ := by
  have hr : (1+|log (τ^2)|)/2 ≤ 1+|log τ| := by
    rw [Real.log_pow,abs_mul,Nat.abs_cast]
    push_cast
    linarith only
  have ht₂ : τ^2 ≤ 1/2 := by nlinarith
  obtain ⟨k,hk,L,hL⟩ := near_volume hD hU hm (pow_pos ht 2) ht₂ hf
    (fun y hy => (ball_subset_ball hr).trans (hs y hy))
  refine ⟨k,hk,L,?_⟩
  intro x hx
  have hc := cap_le_norm_sq ((sectionMetric hD).J x)
  rw [(sectionMetric hD).norm_ext] at hc
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  exact (hL x hx).trans (mul_le_mul (half_le_self (sq_nonneg τ)) hc
    (cap_nonneg _) (sq_nonneg _))

end DrumProof.Grid.Frequency
