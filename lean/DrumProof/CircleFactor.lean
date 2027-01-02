-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.CircleMoments
public import DrumProof.RootSum
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real

open Sampling

def factorFraction (n : ℕ) : Fractions (Fin (2*n+1)) where
  b := 0
  z := sample (2*n+1)
  c := fun i => -(factorPolynomial n).eval (sample (2*n+1) i) *
    sample (2*n+1) i / ↑(2*n+1 : ℕ)

theorem factor_cost (n : ℕ) : (factorFraction n).cost ≤ 8*8^n := by
  let N := 2*n+1
  have hp : 0 < (N:ℝ) := by unfold N; positivity
  have hh (i : Fin N) : ‖(factorFraction n).c i‖ ≤ (8*8^n)/(N:ℝ) := by
    simp only [factorFraction,norm_div,norm_mul,norm_neg,Complex.norm_natCast,sample_norm]
    apply div_le_div_of_nonneg_right _ hp.le
    linarith only [factor_bound_four n (sample N i) (sample_norm i)]
  have he : (factorFraction n).b = 0 := rfl
  rw [Fractions.cost,he,norm_zero,zero_add]
  apply (Finset.sum_le_sum fun i _ => hh i).trans_eq
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀ _ hp.ne']

theorem factor_formula (n : ℕ) {y : ℂ} (hy : ‖y‖ ≤ 1) :
    (1-(y/4)^(2*n+1)) * (factorFraction n).val y = (factorPolynomial n).eval y := by
  let N := 2*n+1
  have hp : (N:ℂ) ≠ 0 := by unfold N; positivity
  have ht (i : Fin N) : sample N i ≠ y := fun he =>
    (by linarith [sample_norm i,congrArg norm he] : False)
  have hv (i : Fin N) : (factorFraction n).c i / (y-(factorFraction n).z i) =
      ((factorPolynomial n).eval (sample N i) * (sample N i / (sample N i-y)))/(N:ℂ) := by
    change (-_ * sample N i / (N:ℂ)) / (y-sample N i) = _
    rw [← neg_sub (sample N i),div_neg,neg_mul,neg_div,neg_div,neg_neg]
    ring
  have he : (factorFraction n).b = 0 := rfl
  rw [Fractions.val,he,zero_add]
  simp_rw [hv]
  rw [← Finset.sum_div,← mul_div_assoc,interpolate
    (show (factorPolynomial n).natDegree < N from (factor_degree n).trans_lt (by unfold N; omega))
    ht,mul_div_cancel_left₀ _ hp]

theorem circle_error (n : ℕ) {y : ℂ} (hy : ‖y‖ ≤ 1) :
    ‖(y/4)^(2*n+1)‖ ≤ 1/4 * (1/16:ℝ)^n := by
  rw [norm_pow,norm_div,Complex.norm_ofNat]
  apply (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hy (by norm_num : (0:ℝ) ≤ 4))
    (2*n+1)).trans_eq
  rw [pow_succ,pow_mul,mul_comm]
  norm_num

theorem factor_uniform (n : ℕ) {y : ℂ} (hy : ‖y‖ ≤ 1) :
    ‖(factorFraction n).val y‖ ≤ 4*(8/3:ℝ)^n := by
  have hh := circle_error n hy
  have hs := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/16) (by norm_num) (n := n)
  have ht : 1/2 ≤ ‖1-(y/4)^(2*n+1)‖ := by
    linarith [norm_sub_norm_le (1:ℂ) ((y/4)^(2*n+1)),norm_one (α := ℂ)]
  have he := congrArg norm (factor_formula n hy)
  rw [norm_mul] at he
  linarith only [he,factor_bound_one n y hy,
    mul_le_mul_of_nonneg_right ht (norm_nonneg ((factorFraction n).val y))]

theorem factor_approx (n : ℕ) {y : ℂ} (hy : ‖y‖ ≤ 1) (hz : ‖(1-y)/2‖ ≤ 1/2) :
    ‖(factorFraction n).val y - analyticFactor ((1-y)/2)‖ ≤ 7*(2/3:ℝ)^n := by
  have he : (factorFraction n).val y - (factorPolynomial n).eval y =
      (y/4)^(2*n+1) * (factorFraction n).val y := by
    rw [← factor_formula n hy]
    ring
  have hh : ‖(factorFraction n).val y - (factorPolynomial n).eval y‖ ≤ (2/3:ℝ)^n := by
    rw [he,norm_mul]
    apply (mul_le_mul (circle_error n hy) (factor_uniform n hy) (norm_nonneg _)
      (by positivity)).trans
    rw [mul_mul_mul_comm,← mul_pow,show (1/4:ℝ)*4 = 1 by norm_num,one_mul]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) n
  apply (norm_sub_le_norm_sub_add_norm_sub _ ((factorPolynomial n).eval y) _).trans
  rw [norm_sub_rev ((factorPolynomial n).eval y)]
  have ht := factor_series hz n
  rw [← factor_eval n y,pow_succ] at ht
  linarith only [hh,ht,pow_nonneg (by norm_num : (0:ℝ) ≤ 2/3) n]

end DrumProof.Grid.Frequency
