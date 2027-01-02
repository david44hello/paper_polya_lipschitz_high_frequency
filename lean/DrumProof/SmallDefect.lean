-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.WallShift
import Mathlib.Tactic

@[expose] public noncomputable section
set_option autoImplicit false

namespace DrumProof.Barrier
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {R D : H →ₗ[ℝ] H} {δ : ℝ}

theorem small_defect_inner (_hδ : 0 < δ) (hr : ∀ x, ‖R x‖ ≤ ‖x‖)
    (h : ∀ x, ‖D x-R x‖ ≤ 3*δ*‖x‖) :
    ∀ x, 0 ≤ ⟪D x,x⟫_ℝ → ⟪D x,x⟫_ℝ ≤ (1+3*δ)*‖x‖^2 := by
  intro x hx
  have hd : ‖D x‖ ≤ (1+3*δ)*‖x‖ := by
    linarith only [norm_sub_norm_le (D x) (R x),h x,hr x]
  rw [← abs_of_nonneg hx]
  exact (abs_real_inner_le_norm (D x) x).trans (by
    rw [sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hd (norm_nonneg x))

/-- Expand at the contractive map, keeping the squared difference nonnegative. -/
theorem small_defect_sq (hδ : 0 < δ) (hr : ∀ x, ‖R x‖ ≤ ‖x‖)
    (h : ∀ x, ‖D x-R x‖ ≤ 3*δ*‖x‖) :
    ∀ x ≠ 0, ‖R x‖^2 < ‖D x‖^2 + 7*δ*‖x‖^2 := by
  intro x hx
  have hd := norm_sub_norm_le (R x) (D x)
  rw [norm_sub_rev] at hd
  linarith only [sq_nonneg (‖R x‖-‖D x‖),
    mul_le_mul_of_nonneg_right (hd.trans (h x)) (norm_nonneg (R x)),
    mul_le_mul_of_nonneg_left (hr x) (mul_nonneg hδ.le (norm_nonneg x)),
    mul_pos hδ (pow_pos (norm_pos_iff.mpr hx) 2)]

theorem small_defect_constants {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/250) :
    4*(7*t^6) ≤ (t^2)^2 ∧
    1+3*t^8 + 7*t^6 ≤ 2 ∧
    3*t^8 + 7*t^6 + t^2/1000 ≤ t/16 := by
  have ht₁ : t ≤ 1 := by linarith only [ht']
  have ht₂ : t^2 ≤ t/250 := by
    linarith only [mul_le_mul_of_nonneg_right ht' ht.le]
  have ht₆ := pow_le_pow_of_le_one ht.le ht₁ (by decide : 2 ≤ 6)
  have ht₈ := pow_le_pow_of_le_one ht.le ht₁ (by decide : 2 ≤ 8)
  refine ⟨?_,?_,?_⟩
  · have hb : 28*t^2 ≤ 1 := by linarith only [ht₂,ht']
    linarith only [mul_le_mul_of_nonneg_right hb (pow_nonneg ht.le 4)]
  · linarith only [ht₆,ht₈,ht₂,ht']
  · linarith only [ht₆,ht₈,ht₂,ht]

end DrumProof.Barrier
