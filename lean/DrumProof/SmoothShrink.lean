-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Real
open scoped ContDiff

/-- A smooth contraction fixing zero that removes up to ε in absolute value,
with a uniform quadratic error in the squared magnitude. -/
theorem smooth_shrink {ε : ℝ} (he : 0 < ε) :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ F 0 = 0 ∧ (∀ x, |deriv F x| ≤ 1) ∧
      (∀ x, |F x| ≤ |x|) ∧ (∀ x, |x - F x| ≤ ε) ∧
      ∀ x, (F x)^2 + 2*ε*|x| ≤ x^2 + 3*ε^2 := by
  let r := fun x : ℝ => √(ε^2 + x^2)
  have hp (x : ℝ) : 0 < ε^2 + x^2 := add_pos_of_pos_of_nonneg (pow_pos he 2) (sq_nonneg x)
  have hr (x : ℝ) : 0 < r x := sqrt_pos.mpr (hp x)
  have he' (x : ℝ) : ε / r x ≤ 1 :=
    (div_le_one (hr x)).mpr (le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg x)))
  have hx (x : ℝ) : |x| ≤ r x := by
    apply le_sqrt_of_sq_le
    rw [sq_abs]
    exact le_add_of_nonneg_left (sq_nonneg ε)
  have hbalance (x : ℝ) : r x - x * (x / r x) = ε^2 / r x := by
    have hs : r x ^ 2 = ε^2 + x^2 := sq_sqrt (hp x).le
    rw [← mul_div_assoc, sub_div' (hr x).ne', ← sq, ← sq, hs, add_sub_cancel_right]
  have hshift (x : ℝ) : |ε * (x / r x)| ≤ ε := by
    rw [abs_mul, abs_of_pos he, abs_div, abs_of_pos (hr x)]
    exact mul_le_of_le_one_right he.le ((div_le_one (hr x)).mpr (hx x))
  refine ⟨fun x => x - ε * (x / r x), ?_, by simp, ?_, ?_, ?_, ?_⟩
  · have hs : ContDiff ℝ ∞ r := by
      apply ContDiff.sqrt _ (fun x => (hp x).ne')
      exact contDiff_const.add (contDiff_id.pow 2)
    exact contDiff_id.sub (contDiff_const.mul (contDiff_id.div hs fun x => (hr x).ne'))
  · intro x
    have hd : HasDerivAt (fun y : ℝ => ε^2 + y^2) (2*x) x := by
      simpa using (hasDerivAt_pow 2 x).const_add (ε^2)
    have hdr : HasDerivAt r (x / r x) x := by
      rw [← mul_div_mul_left x (r x) (two_ne_zero : (2 : ℝ) ≠ 0)]
      exact hd.sqrt (hp x).ne'
    have hF : HasDerivAt (fun y => y - ε * (y / r y)) (1 - (ε / r x)^3) x := by
      have h := (hasDerivAt_id' x).sub (((hasDerivAt_id' x).fun_div hdr (hr x).ne').const_mul ε)
      rw [one_mul, hbalance, div_div, ← mul_div_assoc, ← pow_succ' ε 2,
        ← pow_succ' (r x) 2, ← div_pow] at h
      exact h
    have hn := div_nonneg he.le (hr x).le
    rw [hF.deriv, abs_of_nonneg (sub_nonneg.mpr (pow_le_one₀ hn (he' x)))]
    exact sub_le_self _ (pow_nonneg hn _)
  · intro x
    change |x - ε * (x / r x)| ≤ |x|
    rw [mul_div_left_comm ε, ← mul_one_sub, abs_mul, abs_of_nonneg (sub_nonneg.mpr (he' x))]
    exact mul_le_of_le_one_right (abs_nonneg x) (sub_le_self _ (div_nonneg he.le (hr x).le))
  · intro x
    rw [sub_sub_cancel]
    exact hshift x
  · intro x
    have hb : ε^2 / r x ≤ ε := by
      rw [sq, mul_div_assoc]
      exact mul_le_of_le_one_right he.le (he' x)
    have hc : |x| - ε ≤ x * (x / r x) := by linarith only [hx x, hbalance x, hb]
    linarith only [mul_le_mul_of_nonneg_left hc he.le,
      sq_le_sq.mpr ((hshift x).trans (le_abs_self ε))]

end DrumProof.Grid.Frequency
