-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.ConeData
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Real
open scoped InnerProductSpace ComplexConjugate

set_option autoImplicit false

namespace Cone
variable {m : ℕ} {v : E m} {σ : ℝ}

theorem factor_axis (hv : ‖v‖ = 1) (ξ : E m) :
    kin ξ = axis v ξ ^ 2 + kin (side v ξ) := by
  unfold kin axis side
  rw [mul_pow (2*π) ‖ξ - _‖,norm_sub_sq_real,real_inner_smul_right,
    real_inner_comm v ξ,norm_smul,hv,mul_one,Real.norm_eq_abs,sq_abs]
  ring

private theorem denom_re_pos (hs : 0 < σ) (x : ℝ) :
    0 < ((σ : ℂ) - Complex.I * x).re := by
  simpa [Complex.mul_re] using hs

private theorem branch_sq (σ x : ℝ) :
    branch σ x ^ 2 = ((σ : ℂ) - Complex.I * x)⁻¹ := by
  rw [branch,← Complex.cpow_mul_nat,show -(1/2:ℂ) * (↑(2:ℕ) : ℂ) = -1 by norm_num,
    Complex.cpow_neg_one]

/-- The product of the absolute imaginary parts of the two denominators
is exactly the distance of the kinetic energy from the threshold. -/
private theorem pair_estimate (hv : ‖v‖ = 1) (hs : 0 < σ) (ξ : E m)
    (h : kin (side v ξ) ≤ 1) : √|kin ξ - 1| * ‖pair v σ ξ‖ ≤ 1 := by
  let D (x : ℝ) : ℂ := σ - Complex.I * x
  have hp (x : ℝ) : 0 < ‖D x‖ := (denom_re_pos hs x).trans_le (Complex.re_le_norm _)
  have hi (x : ℝ) : |x| ≤ ‖D x‖ := by
    simpa [D,Complex.mul_im] using Complex.abs_im_le_norm (D x)
  have he : kin ξ - 1 = (axis v ξ + height v ξ) * (axis v ξ - height v ξ) := by
    rw [factor_axis hv,← sq_sub_sq,height,sq_sqrt (sub_nonneg.mpr h)]
    ring
  apply (sq_le_one_iff₀ (by positivity)).mp
  rw [mul_pow,sq_sqrt (abs_nonneg _),← norm_pow,pair,mul_pow,branch_sq,branch_sq,
    ← mul_inv,norm_inv,norm_mul,← div_eq_mul_inv,div_le_one₀ (mul_pos (hp _) (hp _)),
    he,abs_mul]
  exact mul_le_mul (hi _) (hi _) (abs_nonneg _) (hp _).le

theorem pair_bound_low (hv : ‖v‖ = 1) (hs : 0 < σ) (ξ : E m) (h : kin ξ ≤ 1) :
    ‖(beta ξ : ℂ) * pair v σ ξ‖ ≤ symbol ξ := by
  have ht : kin (side v ξ) ≤ 1 := by
    rw [factor_axis hv] at h
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans h
  have hb := pair_estimate hv hs ξ ht
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)] at hb
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,beta,high,max_eq_right (sub_nonpos.mpr h),
    sqrt_zero,sub_zero,abs_of_nonneg (pow_nonneg (symbol_bounds ξ).1 _),pow_succ',
    symbol_sq,f,max_eq_left (sub_nonneg.mpr h),mul_assoc]
  exact mul_le_of_le_one_right (symbol_bounds ξ).1 hb

theorem pair_bound (hv : ‖v‖ = 1) (hs : 0 < σ) (ξ : E m)
    (h : kin (side v ξ) ≤ 1) : ‖(beta ξ : ℂ) * pair v σ ξ‖ ≤ 1 := by
  rcases le_total (kin ξ) 1 with hξ | hξ
  · exact (pair_bound_low hv hs ξ hξ).trans (symbol_bounds ξ).2
  have hz : symbol ξ = 0 := by simp [symbol,f,max_eq_right (sub_nonpos.mpr hξ)]
  have hb := pair_estimate hv hs ξ h
  rw [abs_of_nonneg (sub_nonneg.mpr hξ)] at hb
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,beta,hz,zero_pow (by decide),zero_sub,
    abs_neg,abs_of_nonneg (sqrt_nonneg _),high,max_eq_left (sub_nonneg.mpr hξ)]
  exact hb

theorem pair_real (hs : 0 < σ) (v ξ : E m) : pair v σ (-ξ) = conj (pair v σ ξ) := by
  have hc (x : ℝ) : branch σ (-x) = conj (branch σ x) := by
    have ha := Complex.arg_lt_pi_iff.mpr (Or.inl (denom_re_pos hs (-x)).le)
    simpa [branch,map_ofNat,sub_eq_add_neg] using Complex.cpow_conj _ (-(1/2:ℂ)) ha.ne
  have ha : axis v (-ξ) = -axis v ξ := by rw [axis,axis,inner_neg_right,mul_neg]
  have ht : side v (-ξ) = -side v ξ := by
    rw [side,side,inner_neg_right,neg_smul,neg_sub_neg,neg_sub]
  have hh : height v (-ξ) = height v ξ := by rw [height,height,ht,kin,kin,norm_neg]
  rw [pair,pair,ha,hh,map_mul,← hc,← hc,mul_comm]
  simp only [sub_eq_add_neg,neg_add,neg_neg]

theorem pair_continuous (hs : 0 < σ) (v : E m) : Continuous (pair v σ) := by
  have hb : Continuous (branch σ) := by
    unfold branch
    exact Continuous.cpow (by fun_prop) continuous_const fun x => Or.inl (denom_re_pos hs x)
  have ha : Continuous (axis v) := by unfold axis; fun_prop
  have hh : Continuous (height v) := by unfold height kin side; fun_prop
  exact (hb.comp (ha.add hh)).mul (hb.comp (ha.sub hh))

theorem beta_continuous (m : ℕ) : Continuous (beta (m := m)) := by
  unfold beta symbol f high kin
  fun_prop

end Cone

end DrumProof.Grid.Frequency
