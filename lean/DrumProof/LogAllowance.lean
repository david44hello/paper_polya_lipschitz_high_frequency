-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Barrier
open Real Filter
open scoped Topology

/-- A common factor for the logarithms at δ = t^8 and tγ = t^6. -/
def logCost (n : ℕ) (t : ℝ) := (1 + 8 * |log t|)^n

theorem logCost_ge_one (n : ℕ) (t : ℝ) : 1 ≤ logCost n t :=
  one_le_pow₀ (le_add_of_nonneg_right (by positivity))

theorem logCost_dominates {j : ℕ} (hj : j ≤ 8) (n : ℕ) (t : ℝ) :
    (1 + |log (t^j)|)^n ≤ logCost n t := by
  rw [log_pow,abs_mul,Nat.abs_cast]
  apply pow_le_pow_left₀ (by positivity)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (abs_nonneg _))

theorem logCost_small (n : ℕ) :
    Tendsto (fun t : ℝ => t*logCost n t) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => |log t|^n*t) (𝓝[>] 0) (𝓝 0) := by
    have ht := (isLittleO_abs_log_rpow_rpow_nhdsGT_zero (n : ℝ)
      (show (-1:ℝ) < 0 by norm_num)).tendsto_div_nhds_zero
    simpa [Real.rpow_natCast,Real.rpow_neg_one] using ht
  have hb : Tendsto (fun t : ℝ => 9^n * (|log t|^n*t)) (𝓝[>] 0) (𝓝 0) := by
    simpa using h.const_mul ((9:ℝ)^n)
  refine squeeze_zero' ?_ ?_ hb
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_nonneg (le_of_lt ht) (zero_le_one.trans (logCost_ge_one n t))
  filter_upwards [self_mem_nhdsWithin,tendsto_log_nhdsGT_zero.eventually
    (eventually_le_atBot (-1))] with t ht hlog
  rw [← mul_assoc,← mul_pow,mul_comm t]
  refine mul_le_mul_of_nonneg_right ?_ (le_of_lt ht)
  unfold logCost
  exact pow_le_pow_left₀ (by positivity) (by linarith [neg_le_abs (log t)]) n

theorem choose_threshold (n : ℕ) {C ε t₀ : ℝ} (he : 0 < ε) (ht : 0 < t₀) :
    ∃ t : ℝ, 0 < t ∧ t < t₀ ∧ t ≤ 1/250 ∧ C*t*logCost n t ≤ ε := by
  have h : Tendsto (fun t => C*(t*logCost n t)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (logCost_small n).const_mul C
  obtain ⟨t,h₁,h₂,h₃,h₄⟩ := ((h.eventually_lt_const he).and
    ((show ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Set.Ioo 0 t₀ from Ioo_mem_nhdsGT ht).and
      (show ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Set.Ioc 0 (1/250) from Ioc_mem_nhdsGT (by norm_num)))).exists
  exact ⟨t,h₂.1,h₂.2,h₄,by rw [mul_assoc]; exact h₁.le⟩

end DrumProof.Barrier
