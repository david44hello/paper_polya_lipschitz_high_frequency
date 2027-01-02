-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.BallConditions
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology

variable {m : ℕ} {δ r R : ℝ} {z : ℂ}

/-- The two real components of a pole solution have complex Fourier
coefficients. The skew cross terms cancel in the sum of their squares. -/
theorem coupled_norm (r : ℝ) (z X Y : ℂ) :
    ‖(↑(r + (1-z.re) - 1) : ℂ) * X + (z.im : ℂ) * Y‖^2 +
      ‖(↑(r + (1-z.re) - 1) : ℂ) * Y + (↑(-z.im) : ℂ) * X‖^2 =
      ‖(r:ℂ)-z‖^2 * (‖X‖^2 + ‖Y‖^2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im]
  ring

def drift (ξ : E m) (g : Fin m → ℂ) :=
  ∑ i : Fin m, (↑(2 * (2 * π * ξ i)) : ℂ) * Complex.I * g i

theorem drift_sq (ξ : E m) (g : Fin m → ℂ) :
    ‖drift ξ g‖^2 ≤ 4 * kin ξ * ∑ i, ‖g i‖^2 := by
  have hd : (∑ i : Fin m, |2 * (2 * π * ξ i)|^2) = 4 * kin ξ := by
    simp only [sq_abs, kin, mul_pow, EuclideanSpace.real_norm_sq_eq, ← Finset.mul_sum]
    ring
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => |2 * (2 * π * ξ i)|) (fun i => ‖g i‖)
  rw [hd] at h
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) h
  apply (norm_sum_le _ _).trans
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one, abs_mul,
    le_refl]

theorem source_sq (ξ : E m) (l : ℂ) (g : Fin m → ℂ) :
    ‖l - drift ξ g‖^2 ≤ (1 + kin ξ) * (2 * ‖l‖^2 + 8 * ∑ i, ‖g i‖^2) := by
  have hr : 0 ≤ kin ξ := sq_nonneg _
  have hg : 0 ≤ ∑ i, ‖g i‖^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hh := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le l (drift ξ g)) 2
  nlinarith only [hh, sq_nonneg (‖l‖ - ‖drift ξ g‖), drift_sq ξ g, hg,
    mul_nonneg hr (sq_nonneg ‖l‖)]

/-- Large frequencies gain a factor increasing with the cutoff radius,
even when the pole is very close to the positive real axis. -/
theorem window_high (hz : ‖z‖ ≤ 2) (hr : 4 ≤ r) :
    (r/8) * (1+r) ≤ ‖(r:ℂ)-z‖^2 := by
  have ht := norm_sub_norm_le (r:ℂ) z
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < r)] at ht
  have hh : r/2 ≤ ‖(r:ℂ)-z‖ := by linarith
  nlinarith only [hr,pow_le_pow_left₀ (by linarith : 0 ≤ r/2) hh 2]

theorem window_outside (hz : ‖z‖ ≤ 2) (hR : 4 ≤ R) {ξ : E m}
    (hξ : ξ ∈ (ball (0 : E m) R)ᶜ) :
    (R/8) * (1 + kin ξ) ≤ ‖(kin ξ:ℂ) - z‖^2 := by
  have hp : R ≤ ‖ξ‖ := le_of_not_gt (fun h => hξ (mem_ball_zero_iff.mpr h))
  have he : ‖ξ‖ ≤ 2 * π * ‖ξ‖ := by
    exact le_mul_of_one_le_left (norm_nonneg _) (by linarith [Real.one_le_pi_div_two])
  have hl : R ≤ kin ξ := by unfold kin; nlinarith
  exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hl (by norm_num : (0:ℝ) ≤ 8))
    (by linarith : 0 ≤ 1 + kin ξ)).trans (window_high hz (hR.trans hl))

theorem window_global (hz : GoodPole δ z) (hr : 0 ≤ r) :
    (δ^2/5) * (1+r) ≤ ‖(r:ℂ) - z‖^2 := by
  have hd : δ^2 ≤ 1 := by simpa using pow_le_pow_left₀ hz.1.le hz.2.1 2
  rcases le_total 4 r with hn | hn
  · exact (mul_le_mul_of_nonneg_right (by linarith : δ^2/5 ≤ r/8)
      (by linarith : 0 ≤ 1+r)).trans (window_high hz.2.2.1 hn)
  apply le_trans _ (pow_le_pow_left₀ hz.1.le (hz.2.2.2 r hr) 2)
  nlinarith only [mul_le_mul_of_nonneg_left hn (sq_nonneg δ)]

end DrumProof.Grid.Frequency
