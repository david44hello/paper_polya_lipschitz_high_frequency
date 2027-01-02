-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.CircleFactor
public import DrumProof.FractionProduct
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real

open Complex (I)
open Sampling

variable {B : ℝ} {z v : ℂ}

theorem pow_distance (hv : ‖v‖ ≤ 8) (hz : ‖z‖ ≤ 8) (k : ℕ) :
    ‖v^k - z^k‖ ≤ 16^k * ‖v-z‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show v^(k+1)-z^(k+1) = (v^k-z^k)*v + z^k*(v-z) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,norm_pow,pow_succ]
    have he := mul_le_mul ih hv (norm_nonneg _) (by positivity)
    have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
      (hz.trans (by norm_num : (8:ℝ) ≤ 16)) k) (norm_nonneg (v-z))
    linarith only [he,hh,show 0 ≤ 16^k*‖v-z‖ by positivity]

theorem odd_imaginary (s : ℝ) (n : ℕ) : (((s:ℂ)*I)^(2*n+1)).re = 0 := by
  rw [pow_succ,pow_mul,mul_pow,Complex.I_sq]
  simp [← Complex.ofReal_pow,← Complex.ofReal_neg,← Complex.ofReal_one,← Complex.ofReal_mul]

/-- The sample circle has odd order. Its powers distinguish every sample
from every imaginary number, with uniform control even near the circle. -/
theorem separated (hz : ImaginaryPole B z) (n : ℕ) (i : Fin (2*n+1)) :
    1 ≤ 16^(2*n+1)*‖z-sample (2*n+1) i‖ := by
  obtain ⟨s,_,_,rfl⟩ := hz
  let v := sample (2*n+1) i
  have hv : ‖v‖ = 4 := sample_norm i
  rw [norm_sub_rev]
  by_cases hs : ‖(s:ℂ)*I‖ ≤ 8
  · have h := pow_distance (hv.le.trans (by norm_num : (4:ℝ) ≤ 8)) hs (2*n+1)
    refine (le_trans ?_ (Complex.re_le_norm _)).trans h
    rw [Complex.sub_re,odd_imaginary,sub_zero,show v^(2*n+1) = 4^(2*n+1) from sample_power i]
    norm_cast
    exact Nat.one_le_pow _ _ (by decide)
  refine one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) ?_
  have ht := norm_sub_norm_le ((s:ℂ)*I) v
  rw [norm_sub_rev] at ht
  change 1 ≤ ‖v - (s:ℂ)*I‖
  linarith

def Acceptable (B : ℝ) (z : ℂ) : Prop := ImaginaryPole B z ∨ ‖z‖ = 4

theorem different {y : ℝ} (hb : 0 < B) (hz : Acceptable B z) (hy : |y| ≤ 1) :
    (y:ℂ) ≠ z := by
  rintro rfl
  rcases hz with ⟨s,hs,_,he⟩|he
  · have hm := congrArg Complex.im he
    simp at hm
    have hh := (inv_pos.mpr hb).trans_le hs
    simp [← hm] at hh
  rw [Complex.norm_real,Real.norm_eq_abs] at he
  linarith

end DrumProof.Grid.Frequency
