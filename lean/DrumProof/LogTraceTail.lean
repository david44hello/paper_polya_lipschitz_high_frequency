-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.LogAllowance
public import DrumProof.RankTrace
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Barrier
open Real Filter
open scoped Topology

set_option autoImplicit false

private theorem logCost_dyadic_le (n : ℕ) {t : ℝ} (ht : 0 < t)
    {i j : ℕ} (hi : i ≤ j + 1) :
    logCost n (t / 2^i) ≤ 9^n * ((j : ℝ) + 1)^n * logCost n t := by
  have htwo : |log 2| ≤ 1 := by
    rw [abs_of_nonneg (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))]
    linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hl : |log (t / 2^i)| ≤ |log t| + ((j : ℝ) + 1) := by
    rw [log_div ht.ne' (by positivity), log_pow]
    refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul, Nat.abs_cast]
    exact (mul_le_of_le_one_right (Nat.cast_nonneg i) htwo).trans (by exact_mod_cast hi)
  unfold logCost
  rw [← mul_pow, ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  nlinarith [abs_nonneg (log t), mul_nonneg (Nat.cast_nonneg j) (abs_nonneg (log t))]

/-- Summing dyadic trace increments preserves the eighth power and the original
logarithmic allowance, with a constant depending only on its exponent. -/
theorem log_trace_tail (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {t : ℝ}, 0 < t → t ≤ 1 → ∀ (f : ℕ → ℝ) {K l : ℝ},
      0 ≤ K → Tendsto f atTop (𝓝 l) →
      (∀ j : ℕ, |f (j+1) - f j| ≤ K * (t / 2^j)^8 *
        (logCost n (t / 2^j) + logCost n (t / 2^(j+1)))) →
      |f 0 - l| ≤ C * K * t^8 * logCost n t := by
  let w (j : ℕ) := ((j : ℝ) + 1)^n * ((1/2 : ℝ)^8)^j
  have hw : Summable w := by
    have hr : ‖(1/2 : ℝ)^8‖ < 1 := by norm_num [Real.norm_eq_abs]
    have hs := summable_pow_mul_geometric_of_norm_lt_one n hr
    convert (hs.comp_injective Nat.succ_injective).mul_right ((2 : ℝ)^8) using 1
    funext j
    simp only [w, Function.comp_apply, Nat.cast_succ, pow_succ _ j]
    ring
  have hp (j : ℕ) : 0 < w j := by unfold w; positivity
  have hsum := hw.tsum_pos (fun j => (hp j).le) 0 (hp 0)
  refine ⟨2 * 9^n * (∑' j, w j), by positivity, ?_⟩
  intro t ht _ f K l hK hf hstep
  rw [← Real.dist_eq]
  refine (dist_le_tsum_of_dist_le_of_tendsto₀ _ ?_
    (hw.mul_right (2 * 9^n * K * t^8 * logCost n t)) hf).trans_eq ?_
  · intro j
    rw [dist_comm, Real.dist_eq]
    refine (hstep j).trans ?_
    apply (mul_le_mul_of_nonneg_left (add_le_add
      (logCost_dyadic_le n ht (Nat.le_succ j))
      (logCost_dyadic_le n ht (le_refl (j+1)))) (by positivity)).trans_eq
    have hd : (t / 2^j)^8 = t^8 * ((1/2 : ℝ)^8)^j := by
      rw [← pow_mul, Nat.mul_comm 8 j, pow_mul, div_pow, div_pow, one_pow]
      ring
    rw [hd]
    unfold w
    ring
  · rw [hw.tsum_mul_right]
    ring

end DrumProof.Barrier
