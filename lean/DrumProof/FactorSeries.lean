-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.PanelError
public import DrumProof.PanelKernel
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real

open PanelKernel Metric Polynomial

def analyticFactor (z : ℂ) := (root (1-z))⁻¹

theorem factor_disk {z : ℂ} (hz : ‖z‖ ≤ 3/4) :
    DifferentiableAt ℂ analyticFactor z ∧ ‖analyticFactor z‖ ≤ 2 := by
  have he : 1/4 ≤ (1-z).re := by
    rw [Complex.sub_re,Complex.one_re]
    linarith [Complex.re_le_norm z]
  have hp : 1/2 ≤ ‖root (1-z)‖ := by
    have h := he.trans (Complex.re_le_norm (1-z))
    rw [← root_sq (1-z),norm_pow] at h
    nlinarith [norm_nonneg (root (1-z))]
  have hd : DifferentiableAt ℂ (fun x : ℂ => 1-x) z := by fun_prop
  have hr : DifferentiableAt ℂ (fun x : ℂ => root (1-x)) z :=
    hd.cpow (differentiableAt_const _) (Or.inl (show 0 < (1-z).re by linarith))
  have hq : 0 < ‖root (1-z)‖ := by linarith
  refine ⟨hr.inv (norm_pos_iff.mp hq),?_⟩
  rw [analyticFactor,norm_inv,inv_le_iff_one_le_mul₀ hq]
  linarith

def taylorCoeff (n : ℕ) := iteratedDeriv n analyticFactor 0 / (n.factorial : ℂ)

theorem factor_terms (n : ℕ) : ‖taylorCoeff n‖ ≤ 2*(4/3:ℝ)^n := by
  have hc : DifferentiableOn ℂ analyticFactor (closedBall 0 (3/4)) := by
    intro z hz
    exact (factor_disk (by simpa [mem_closedBall] using hz : ‖z‖ ≤ 3/4)).1.differentiableWithinAt
  have hd : DiffContOnCl ℂ analyticFactor (ball 0 (3/4)) :=
    ⟨hc.mono ball_subset_closedBall,
      hc.continuousOn.mono (closure_minimal ball_subset_closedBall isClosed_closedBall)⟩
  have hh := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n
    (by norm_num : (0:ℝ) < 3/4) hd (fun z hz => (factor_disk
      (show ‖z‖ ≤ 3/4 by simpa [mem_sphere] using (mem_sphere.mp hz).le)).2)
  have hf : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  rw [taylorCoeff,norm_div,Complex.norm_natCast]
  apply (div_le_div_of_nonneg_right hh hf.le).trans_eq
  rw [show (4/3:ℝ) = (3/4)⁻¹ by norm_num,inv_pow]
  field_simp

theorem factor_series {z : ℂ} (hz : ‖z‖ ≤ 1/2) (n : ℕ) :
    ‖analyticFactor z - ∑ j ∈ Finset.range (n+1), taylorCoeff j*z^j‖ ≤
      6*(2/3:ℝ)^(n+1) := by
  have hd : DifferentiableOn ℂ analyticFactor (ball 0 (3/4)) := by
    intro w hw
    exact (factor_disk (show ‖w‖ ≤ 3/4 by simpa using (mem_ball.mp hw).le)).1.differentiableWithinAt
  have hh : z ∈ ball (0:ℂ) (3/4) := by rw [mem_ball,dist_zero_right]; linarith
  have hs : HasSum (fun j => taylorCoeff j*z^j) (analyticFactor z) := by
    simpa only [taylorCoeff,sub_zero,smul_eq_mul,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]
      using Complex.hasSum_taylorSeries_on_ball hd hh
  refine (PanelError.geometric_tail (M := 2) n hs ?_).trans_eq (by ring)
  intro j
  rw [norm_mul,norm_pow]
  refine (mul_le_mul (factor_terms j) (pow_le_pow_left₀ (norm_nonneg _) hz j)
    (by positivity) (by positivity)).trans_eq ?_
  rw [mul_assoc,← mul_pow]
  norm_num

def factorPolynomial (n : ℕ) : Polynomial ℂ :=
  ∑ j ∈ Finset.range (n+1), C (taylorCoeff j) * ((1-X)*C (2⁻¹:ℂ))^j

theorem factor_degree (n : ℕ) : (factorPolynomial n).natDegree ≤ n := by
  refine natDegree_sum_le_of_forall_le _ _ (fun j hj => ?_)
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C,zero_add]
  apply natDegree_pow_le.trans
  have hd : natDegree ((1-X)*C (2⁻¹:ℂ)) ≤ 1 :=
    natDegree_mul_le.trans (by simp; exact (natDegree_sub_le _ _).trans (by simp))
  simpa using Nat.mul_le_mul (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hd

theorem factor_eval (n : ℕ) (y : ℂ) :
    (factorPolynomial n).eval y =
      ∑ j ∈ Finset.range (n+1), taylorCoeff j*((1-y)/2)^j := by
  simp [factorPolynomial,eval_finsetSum,div_eq_mul_inv]

theorem polynomial_bound (n : ℕ) (y : ℂ) {R : ℝ} (hr : 1 ≤ R) (hy : ‖(1-y)/2‖ ≤ R) :
    ‖(factorPolynomial n).eval y‖ ≤ 2*(8/3*R)^n := by
  rw [factor_eval]
  apply (norm_sum_le _ _).trans
  have h (j : ℕ) (hj : j ∈ Finset.range (n+1)) :
      ‖taylorCoeff j * ((1-y)/2)^j‖ ≤ 2*(4/3*R)^n := by
    rw [norm_mul,norm_pow]
    apply (mul_le_mul (factor_terms j) (pow_le_pow_left₀ (norm_nonneg _) hy j)
      (by positivity) (by positivity)).trans
    rw [mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith)
      (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) (by norm_num)
  apply (Finset.sum_le_sum h).trans
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have hn : ((n+1 : ℕ) : ℝ) ≤ 2^n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
  have hr' : 0 < R := by linarith
  apply (mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ 2*(4/3*R)^n)).trans_eq
  rw [show 8/3*R = 2*(4/3*R) by ring,mul_pow (2:ℝ) (4/3*R)]
  ring

theorem factor_bound_one (n : ℕ) (y : ℂ) (hy : ‖y‖ ≤ 1) :
    ‖(factorPolynomial n).eval y‖ ≤ 2*(8/3:ℝ)^n := by
  rw [← mul_one (8/3:ℝ)]
  apply polynomial_bound n y le_rfl
  rw [norm_div,Complex.norm_ofNat]
  linarith [norm_sub_le (1:ℂ) y,norm_one (α := ℂ)]

theorem factor_bound_four (n : ℕ) (y : ℂ) (hy : ‖y‖ = 4) :
    ‖(factorPolynomial n).eval y‖ ≤ 2*(8:ℝ)^n := by
  rw [show (8:ℝ) = 8/3*3 by norm_num]
  apply polynomial_bound n y (by norm_num)
  rw [norm_div,Complex.norm_ofNat]
  linarith [norm_sub_le (1:ℂ) y,norm_one (α := ℂ)]

end DrumProof.Grid.Frequency
