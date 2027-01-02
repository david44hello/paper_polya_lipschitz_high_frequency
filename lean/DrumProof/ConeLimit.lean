-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.ConeBounds
public import DrumProof.ConeTarget
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Real
open scoped InnerProductSpace

set_option autoImplicit false

namespace Cone
variable {m : ℕ} {v ξ : E m}

private theorem branch_continuousAt_zero {g : E m → ℝ} (hg : Continuous g) (hn : g ξ ≠ 0) :
    ContinuousAt (fun p : ℝ × E m => branch p.1 (g p.2)) (0,ξ) := by
  unfold branch
  refine ContinuousAt.cpow (by fun_prop) continuousAt_const (Or.inr ?_)
  simpa [Complex.mul_im] using hn

/-- Away from the threshold the two branches extend continuously to zero damping.
Their product recovers the low band after rescaling and is purely imaginary above it. -/
theorem pair_limit (hv : ‖v‖ = 1) (hs : kin (side v ξ) ≤ 1) (hk : kin ξ ≠ 1) :
    ∃ z : ℂ, ContinuousAt (fun p : ℝ × E m => (beta p.2 : ℂ) * pair v p.1 p.2) (0,ξ) ∧
      z = (beta ξ : ℂ) * pair v 0 ξ ∧ (kin ξ < 1 → z = lowBand ξ) ∧
      (1 < kin ξ → z.re = 0) := by
  have he : (axis v ξ + height v ξ) * (axis v ξ - height v ξ) = kin ξ - 1 := by
    rw [← sq_sub_sq,height,sq_sqrt (sub_nonneg.mpr hs),factor_axis hv ξ]
    ring
  let D (x : ℝ) : ℂ := (0:ℂ) - Complex.I * x
  have hd : D (axis v ξ + height v ξ) * D (axis v ξ - height v ξ) = ↑(1 - kin ξ) := by
    unfold D
    rw [zero_sub,zero_sub,neg_mul_neg,mul_mul_mul_comm,Complex.I_mul_I,neg_one_mul,
      ← Complex.ofReal_mul,he,← Complex.ofReal_neg,neg_sub]
  refine ⟨(beta ξ : ℂ) * pair v 0 ξ,?_,rfl,?_,?_⟩
  · have hn := mul_ne_zero_iff.mp (he.trans_ne (sub_ne_zero.mpr hk))
    have ha : Continuous (axis v) := by unfold axis; fun_prop
    have hh : Continuous (height v) := by unfold height kin side; fun_prop
    have hb : Continuous (fun p : ℝ × E m => (beta p.2 : ℂ)) :=
      Complex.continuous_ofReal.comp ((beta_continuous m).comp continuous_snd)
    exact hb.continuousAt.mul ((branch_continuousAt_zero (ha.add hh) hn.1).mul
      (branch_continuousAt_zero (ha.sub hh) hn.2))
  · intro h
    have ht : -height v ξ < axis v ξ ∧ axis v ξ < height v ξ := by
      apply Real.sq_lt.mp
      rw [factor_axis hv] at h
      linarith
    have hp : (D (axis v ξ + height v ξ)).arg = -(π/2) := by
      apply Complex.arg_eq_neg_pi_div_two_iff.mpr
      simp [D,Complex.mul_re,Complex.mul_im]
      linarith [ht.1]
    have hm : (D (axis v ξ - height v ξ)).arg = π/2 := by
      apply Complex.arg_eq_pi_div_two_iff.mpr
      simp [D,Complex.mul_re,Complex.mul_im,ht.2]
    have harg : (D (axis v ξ + height v ξ)).arg + (D (axis v ξ - height v ξ)).arg ∈
        Set.Ioc (-π) π := by
      rw [hp,hm,neg_add_cancel]
      exact ⟨neg_lt_zero.mpr pi_pos,pi_pos.le⟩
    have hr : (↑(1 - kin ξ) : ℂ) ^ (1/2:ℂ) = ↑(symbol ξ ^ 2) := by
      rw [symbol_sq,f,max_eq_left (sub_nonneg.mpr h.le),sqrt_eq_rpow,
        Complex.ofReal_cpow (sub_nonneg.mpr h.le)]
      norm_num
    have hn : (↑(symbol ξ ^ 2) : ℂ) ≠ 0 := by
      rw [symbol_sq,f,max_eq_left (sub_nonneg.mpr h.le)]
      exact Complex.ofReal_ne_zero.mpr (sqrt_pos.mpr (sub_pos.mpr h)).ne'
    rw [pair,branch,branch,Complex.ofReal_zero,← Complex.mul_cpow harg,hd,Complex.cpow_neg,hr,
      beta,high,max_eq_right (sub_nonpos.mpr h.le),sqrt_zero,sub_zero,pow_succ',
      Complex.ofReal_mul,mul_assoc,mul_inv_cancel₀ hn,mul_one,lowBand]
  · intro h
    have hb : beta ξ ^ 2 = kin ξ - 1 := by
      have hz : symbol ξ = 0 := by simp [symbol,f,max_eq_right (sub_nonpos.mpr h.le)]
      rw [beta,hz,zero_pow (by decide),zero_sub,neg_sq,high,max_eq_left (sub_nonneg.mpr h.le),
        sq_sqrt (sub_nonneg.mpr h.le)]
    have hsq (x : ℝ) : branch 0 x ^ 2 = (D x)⁻¹ := by
      rw [branch,← Complex.cpow_mul_nat,show -(1/2:ℂ) * (↑(2:ℕ) : ℂ) = -1 by norm_num,
        Complex.cpow_neg_one,Complex.ofReal_zero]
    have hz : ((beta ξ : ℂ) * pair v 0 ξ) ^ 2 = Complex.I ^ 2 := by
      rw [mul_pow,← Complex.ofReal_pow,hb,pair,mul_pow,hsq,hsq,← mul_inv,hd,
        ← neg_sub (kin ξ) 1,Complex.ofReal_neg,inv_neg,mul_neg,
        mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hk)),Complex.I_sq]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hz with heq | heq <;> simp [heq]

end Cone

end DrumProof.Grid.Frequency
