-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.ThresholdOperator
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Real

variable {ι : Type} [Fintype ι] {δ a r : ℝ} {z : ℂ}

def pole (z : ℂ) (r : ℝ) := (1 - (r:ℂ)) / ((r:ℂ)-z)
def extraPole (a : ℝ) := (1:ℂ) + (a^4 : ℝ) * Complex.I

theorem pole_gap (a r : ℝ) : a^4 ≤ ‖(r:ℂ)-extraPole a‖ := by
  let b := a^4
  have h : 0 ≤ b := by unfold b; positivity
  have e : extraPole a = 1+(b:ℂ)*Complex.I := rfl
  rw [e]
  simpa [abs_of_nonneg h] using Complex.abs_im_le_norm ((r:ℂ)-(1+(b:ℂ)*Complex.I))

theorem extra_size (ha : 0 < a) (ha' : a ≤ 1) : ‖extraPole a‖ ≤ 2 := by
  let b := a^4
  have h : 0 ≤ b := by unfold b; positivity
  apply (norm_add_le (1:ℂ) ((b:ℂ)*Complex.I)).trans
  rw [norm_one,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h]
  linarith only [show b ≤ 1 from pow_le_one₀ ha.le ha']

theorem circle_gap (ha : 0 < a) (ha' : a ≤ 1) (hz : ‖z‖ = 1) :
    a^8/3 ≤ ‖extraPole a - z‖ := by
  let b := a^4
  have he : extraPole a = 1+(b:ℂ)*Complex.I := rfl
  have hh : ‖extraPole a‖^2 = 1+b^2 := by
    rw [he,Complex.sq_norm,Complex.normSq_apply]
    simp [sq]
  have hd := norm_sub_norm_le (extraPole a) z
  rw [hz] at hd
  have hu := extra_size ha ha'
  have h₀ : 1 ≤ ‖extraPole a‖ := by nlinarith [norm_nonneg (extraPole a)]
  have h₁ : ‖extraPole a‖^2 - 1 ≤ 3*(‖extraPole a‖-1) := by nlinarith
  unfold b at hh
  linarith only [hh,h₁,hd]

/-- Weighted bound for a single simple fraction, including arbitrarily
large frequencies where the input weight is capped. -/
theorem pole_bound (hr : 0 ≤ r) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hz : ‖z‖ ≤ 2) (hsep : δ ≤ ‖(r:ℂ)-z‖) :
    ‖pole z r‖ ≤ 4/δ * √(capped r) := by
  have h₀ := hd.trans_le hsep
  have he : ‖pole z r‖ = |1-r| / ‖(r:ℂ)-z‖ := by
    rw [pole,norm_div,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  rw [he]
  rcases le_total |1-r| 1 with h|h
  · have hm : |1-r| ≤ capped r := by
      refine le_min h ?_
      rcases le_total r 1 with h₁|h₁
      · have ha : f r ^ 2 = 1-r := by
          rw [f,max_eq_left (by linarith),sq_sqrt (by linarith)]
        rw [abs_of_nonneg (sub_nonneg.mpr h₁),← ha]
        exact (sq_le hr).trans (f_le_weight r)
      rw [abs_of_nonpos (by linarith : 1-r ≤ 0),neg_sub]
      exact le_add_of_nonneg_of_le (sqrt_nonneg _) (le_max_left _ _)
    have hv : capped r ≤ √(capped r) := by
      nlinarith only [sq_sqrt (capped_nonneg r),show capped r ≤ 1 from min_le_left _ _,
        sqrt_nonneg (capped r),capped_nonneg r]
    apply (div_le_div_of_nonneg_left (abs_nonneg _) hd hsep).trans
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith [sqrt_nonneg (capped r)]) hd.le
  have hw : capped r = 1 := by
    apply min_eq_left
    rcases le_total r 1 with hl|hl
    · rw [abs_of_nonneg (by linarith : 0 ≤ 1-r)] at h
      simp [show r = 0 by linarith,weight,f,high]
    rw [abs_of_nonpos (by linarith : 1-r ≤ 0)] at h
    exact le_add_of_nonneg_of_le (sqrt_nonneg _) ((by linarith : 1 ≤ r-1).trans (le_max_left _ _))
  rw [hw,sqrt_one,mul_one]
  have hx : |1-r| ≤ 3+‖(r:ℂ)-z‖ := by
    have h₁ := norm_sub_le (1:ℂ) z
    have h₂ := norm_sub_le ((1:ℂ)-z) ((r:ℂ)-z)
    rw [sub_sub_sub_cancel_right,← Complex.ofReal_one,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,Complex.ofReal_one] at h₂
    rw [norm_one] at h₁
    linarith
  rw [div_le_div_iff₀ h₀ hd]
  linarith only [mul_le_mul_of_nonneg_right hx hd.le,
    mul_le_mul_of_nonneg_left hd' h₀.le,hsep]

def rational (b : ℂ) (c z : ι → ℂ) (r : ℝ) := b + ∑ i, c i / ((r:ℂ)-z i)

theorem damped_expansion (b : ℂ) (c z : ι → ℂ) (ha : 0 < a)
    (h : ∀ i, extraPole a ≠ z i) (hr : ∀ i, (r:ℂ) ≠ z i) :
    let w := extraPole a
    let d := fun i => c i / (w-z i)
    damped a r (rational b c z r) = (-b - ∑ i, d i) * pole w r + ∑ i, d i * pole (z i) r := by
  intro w d
  have hn : (r:ℂ)-w ≠ 0 := norm_ne_zero_iff.mp
    (lt_of_lt_of_le (by positivity : 0 < a^4) (pole_gap a r)).ne'
  have he (i) : -pole w r * (c i / ((r:ℂ)-z i)) =
      -(d i * pole w r) + d i * pole (z i) r := by
    have ha' : w - z i ≠ 0 := sub_ne_zero.mpr (h i)
    have hb' : (r:ℂ) - z i ≠ 0 := sub_ne_zero.mpr (hr i)
    unfold pole d
    field_simp
    ring
  have hf : damped a r (rational b c z r) = -pole w r * (b+∑ i, c i / ((r:ℂ)-z i)) := by
    unfold damped rational pole
    have hh : (↑(1-r:ℝ) + ↑(a^4)*Complex.I : ℂ) = -((r:ℂ)-w) := by
      unfold w extraPole
      push_cast
      ring
    rw [hh,div_neg,Complex.ofReal_sub,Complex.ofReal_one]
  rw [hf,mul_add,Finset.mul_sum]
  simp_rw [he,Finset.sum_add_distrib,Finset.sum_neg_distrib,← Finset.sum_mul]
  ring

theorem expansion_bound {b : ℂ} (c z : ι → ℂ) {w : ℂ}
    (hd : 0 < δ) (h : ∀ i, δ ≤ ‖w-z i‖) :
    let d := fun i => c i / (w-z i)
    ‖-b - ∑ i, d i‖ + (∑ i, ‖d i‖) ≤ ‖b‖ + 2*((∑ i, ‖c i‖)/δ) := by
  intro d
  have he : ∑ i, ‖d i‖ ≤ (∑ i, ‖c i‖)/δ := by
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro i _
    unfold d
    rw [norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hd (h i)
  have ht := norm_sub_le (-b) (∑ i, d i)
  rw [norm_neg] at ht
  linarith only [he,ht,norm_sum_le (Finset.univ : Finset ι) d]

end DrumProof.Grid.Frequency
