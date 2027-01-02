-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.ChannelDet
public import DrumProof.Channel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public noncomputable section
namespace DrumProof.Phase.Channel
open Real Set

set_option autoImplicit false

/-- A relative error in a complex amplitude bounds the change of phase on a quarter turn. -/
theorem relative_angle {α β r s ε : ℝ} {z : ℂ}
    (ha : |β - α| ≤ Real.pi / 2) (hr : 0 < r) (hs : 0 < s) (he : 0 ≤ ε)
    (hz : ‖z‖ ≤ ε)
    (h : (s : ℂ) * Complex.exp (↑β * Complex.I) =
      (1 + z) * ((r : ℂ) * Complex.exp (↑α * Complex.I))) :
    |β - α| ≤ 2 * ε := by
  -- Normalize by the target amplitude and rotate the target phase to zero.
  have hrot : (1 : ℂ) =
      (↑(r / s) : ℂ) * ((1 + z) * Complex.exp (↑(α - β) * Complex.I)) := by
    rw [Complex.ofReal_div, div_mul_eq_mul_div, eq_div_iff (Complex.ofReal_ne_zero.mpr hs.ne'),
      one_mul]
    apply mul_right_cancel₀ (Complex.exp_ne_zero (↑β * Complex.I))
    rw [h, mul_assoc (r : ℂ), mul_assoc (1 + z), ← Complex.exp_add,
      Complex.ofReal_sub, sub_mul, sub_add_cancel, mul_left_comm]
  have him := congrArg Complex.im hrot
  rw [Complex.one_im, Complex.im_ofReal_mul, add_mul, one_mul, Complex.add_im,
    Complex.exp_ofReal_mul_I_im] at him
  have hsin : |Real.sin (α - β)| ≤ ε := by
    have hzero := (mul_eq_zero.mp him.symm).resolve_left (div_pos hr hs).ne'
    rw [eq_neg_of_add_eq_zero_left hzero, abs_neg]
    refine (Complex.abs_im_le_norm _).trans ?_
    rwa [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [abs_sub_comm] at ha ⊢
  rw [abs_sin_eq_sin_abs_of_abs_le_pi (ha.trans (half_le_self pi_pos.le))] at hsin
  have hbound := (Real.mul_le_sin (abs_nonneg _) ha).trans hsin
  rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos] at hbound
  linarith only [hbound, mul_le_mul_of_nonneg_left Real.pi_le_four he]

end DrumProof.Phase.Channel
