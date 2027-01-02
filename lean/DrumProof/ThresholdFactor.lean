-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.CoreLog
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Real

variable {a r z d : ℝ}

def capped (r : ℝ) := min 1 (weight r)
theorem capped_nonneg (r : ℝ) : 0 ≤ capped r := le_min zero_le_one (weight_nonneg _)

private theorem absorb (ha : 0 < a) (hz : 0 ≤ z) (h₁ : a^4 ≤ d) (h₂ : z^4 ≤ d) :
    a^4 * z^2 ≤ a * z * d := by
  rcases le_total z a with h|h
  · apply le_trans _ (mul_le_mul_of_nonneg_left h₁ (show 0 ≤ a*z by positivity))
    linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ a^4 * z by positivity)]
  apply le_trans _ (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ a*z))
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le h 3)
    (show 0 ≤ a * z^2 by positivity)]

private theorem cap_facts (hr : 0 ≤ r) (h : |1-r| ≤ 1) :
    |1-r| + f r ≤ 2*capped r ∧ capped r ^ 2 ≤ |1-r| := by
  rcases le_total r 1 with h₁|h₁
  · have he : f r ^ 2 = 1-r := by
      rw [f,max_eq_left (by linarith),sq_sqrt (by linarith)]
    have hp : 0 ≤ f r := sqrt_nonneg _
    have hh : capped r = f r := by
      rw [capped,weight,high,max_eq_right (by linarith),add_zero,min_eq_right (by nlinarith)]
    rw [hh,abs_of_nonneg (by linarith : 0 ≤ 1-r),he]
    exact ⟨by linarith only [he,sq_le hr],le_rfl⟩
  have he : f r = 0 := by rw [f,max_eq_right (by linarith),sqrt_zero]
  rw [abs_of_nonpos (by linarith : 1-r ≤ 0),neg_sub] at h ⊢
  rw [capped,weight,he,high,max_eq_left (by linarith),zero_add,min_eq_right h]
  constructor <;> nlinarith

theorem factor_bound (hr : 0 ≤ r) (ha : 0 < a) (ha' : a ≤ 1)
    (h₁ : a^4 ≤ d) (h₂ : |1-r| ≤ d) :
    a^4*(|1-r| + f r) ≤ 2*a*√(capped r)*d := by
  rcases le_total |1-r| 1 with h|h
  · obtain ⟨hu,hv⟩ := cap_facts hr h
    have he := sq_sqrt (capped_nonneg r)
    have hz : √(capped r)^4 ≤ d := by
      rw [show (4:ℕ) = 2*2 by decide,pow_mul,he]
      exact hv.trans h₂
    have hh := absorb ha (sqrt_nonneg _) h₁ hz
    rw [he] at hh
    linarith only [hh,mul_le_mul_of_nonneg_left hu (show 0 ≤ a^4 by positivity)]
  have he : f r ≤ 1 := by unfold f; simp [hr]
  have ht : capped r = 1 := by
    apply min_eq_left
    rcases le_total r 1 with hl|hl
    · rw [abs_of_nonneg (by linarith : 0 ≤ 1-r)] at h
      have hz : r = 0 := by linarith
      simp [hz,weight,high,f]
    rw [abs_of_nonpos (by linarith : 1-r ≤ 0)] at h
    exact le_add_of_nonneg_of_le (sqrt_nonneg _) ((by linarith : 1 ≤ r-1).trans (le_max_left _ _))
  rw [ht,sqrt_one]
  have hp : 0 ≤ d := (abs_nonneg _).trans h₂
  linarith only [mul_le_mul_of_nonneg_left (show |1-r|+f r ≤ 2*d by linarith)
    (show 0 ≤ a^4 by positivity),
    mul_le_mul_of_nonneg_right (pow_le_of_le_one ha.le ha' (by decide : 4 ≠ 0)) hp]

def damped (a r : ℝ) (g : ℂ) :=
  ((1-r:ℝ) : ℂ) / (↑(1-r:ℝ) + ↑(a^4)*Complex.I) * g

/-- Enforce vanishing on the threshold without losing weighted control.
Using a = s² gives approximation tolerance s⁸ before this step. -/
theorem damped_error (hr : 0 ≤ r) (ha : 0 < a) (ha' : a ≤ 1) {g : ℂ}
    (hg : ‖g - (f r : ℂ)‖ ≤ a^4) :
    ‖damped a r g - (f r : ℂ)‖ ≤ 2*a*√(capped r) := by
  let x := 1-r
  let b : ℝ := a^4
  let D := (x:ℂ) + (b:ℂ)*Complex.I
  have h₁ : a^4 ≤ ‖D‖ := by
    simpa [D,abs_of_nonneg (show 0 ≤ b from pow_nonneg ha.le _)] using Complex.abs_im_le_norm D
  have h₂ : |1-r| ≤ ‖D‖ := by simpa [D,x] using Complex.abs_re_le_norm D
  have hd := lt_of_lt_of_le (by positivity : 0 < a^4) h₁
  have hn := norm_pos_iff.mp hd
  have he : (damped a r g - (f r : ℂ)) * D =
      x*(g - (f r : ℂ)) - (↑(a^4)*Complex.I)*(f r : ℂ) := by
    change ((x:ℂ)/D*g - ↑(f r))*D = _
    rw [sub_mul,mul_right_comm,div_mul_cancel₀ _ hn]
    unfold D b
    ring
  apply le_of_mul_le_mul_right _ hd
  rw [← norm_mul,he]
  apply (norm_sub_le _ _).trans
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one,
    abs_of_nonneg (show 0 ≤ a^4 by positivity),abs_of_nonneg (show 0 ≤ f r from sqrt_nonneg _)]
  unfold x
  linarith only [mul_le_mul_of_nonneg_left hg (abs_nonneg (1-r)),factor_bound hr ha ha' h₁ h₂]

end DrumProof.Grid.Frequency
