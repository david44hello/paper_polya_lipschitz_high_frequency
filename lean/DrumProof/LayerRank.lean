-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.LayerCells
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real

open scoped ENNReal

variable {m : ℕ} {K D : Set (E m)} {τ C : ℝ} {ι : Type} [Fintype ι]
    (hK : MeasurableSet K) (hD : MeasurableSet D)

theorem level_remainder (ht : 0 < τ) :
    remBound (1+|log τ|) (levels τ) ≤ τ := by
  unfold remBound
  apply (Real.log_le_log_iff (by positivity) ht).mp
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num)
    (by positivity),Real.log_exp,Real.log_pow]
  have hh : 72*(1+|log τ|) ≤ (levels τ:ℝ) := Nat.le_ceil _
  have hu := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2/3))
    (Nat.cast_nonneg (α := ℝ) (levels τ+1))
  push_cast at hu ⊢
  linarith only [hh,hu,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3),
    neg_le_abs (log τ),abs_nonneg (log τ)]

theorem layer_rank (hf : volume D ≠ ⊤) (ht : 0 < τ) (ht' : τ ≤ 1/2)
    (p : Patches D ι (1+|log τ|)) :
    nearApprox hK hD τ ((Fintype.card ι:ℝ) * 74^m * rankCost m τ + 4*π*weyl (m+1)*vol D) := by
  obtain ⟨A,hA⟩ := p.control hD (levels τ) hf
  obtain ⟨k,hk,L,hL⟩ := layer_conditions hK hD A (plane_trace hD hA) ht
  refine ⟨k,hk.trans ?_,L,hL⟩
  apply add_le_add
  · push_cast
    unfold rankCost
    rw [mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (levels_upper τ) m)
      (by positivity)
  rw [div_le_iff₀ (by positivity)]
  have he : remBound (1+|log τ|) (levels τ)^2 ≤ τ := by
    exact (pow_le_pow_left₀ (by unfold remBound; positivity)
      (level_remainder ht) 2).trans (by nlinarith)
  have hh : 0 ≤ π * weyl (m+1) * vol D :=
    mul_nonneg (mul_nonneg pi_pos.le (weyl_pos _).le) (vol_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left he hh]

end DrumProof.Grid.Frequency
