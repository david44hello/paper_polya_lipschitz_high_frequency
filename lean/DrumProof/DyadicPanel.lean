-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.PanelNodes
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real

theorem scaled_integral (y : ℝ) {r : ℝ} (hr : 0 < r) :
    (∫ u in Ioc r (2*r), ratKernel y u) = √r * ∫ t in Ioc (1:ℝ) 2, ratKernel (y/r) t := by
  have h := intervalIntegral.smul_integral_comp_mul_left (a := 1) (b := 2) (ratKernel y) r
  rw [smul_eq_mul,mul_one,mul_comm r 2,intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 2),
    intervalIntegral.integral_of_le (by linarith : r ≤ 2*r)] at h
  rw [← h,← integral_const_mul,← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioc fun t ht =>
    rescale_panel y hr (zero_lt_one.trans ht.1)

/-- A single collection of nodes works on every dyadic interval after
dilation. The sum of the absolute quadrature weights is exactly r. -/
theorem dyadic_rule (n : ℕ) :
    ∃ k ≤ n+2, ∃ x w : Fin k → ℝ, (∀ i, x i ∈ Icc (1:ℝ) 2) ∧
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ ∀ y : ℝ, ∀ r : ℝ, 0 < r →
      |(∫ t in Ioc r (2*r), ratKernel y t) - ∑ i, (r*w i) * ratKernel y (r*x i)| ≤
        √r * (336*(2/3:ℝ)^(n+1)) := by
  obtain ⟨k,hk,x,w,hx,hw,ho,h⟩ := uniform_panel n
  refine ⟨k,hk,x,w,hx,hw,ho,?_⟩
  intro y r hr
  have he (i) : (r*w i)*ratKernel y (r*x i) = √r * (w i*ratKernel (y/r) (x i)) := by
    linarith only [congrArg (fun t => w i*t) (rescale_panel y hr
      (show 0 < x i from zero_lt_one.trans_le (hx i).1))]
  simp_rw [he]
  rw [scaled_integral y hr,← Finset.mul_sum,← mul_sub,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left (h _) (sqrt_nonneg _)

end DrumProof.Grid.Frequency
