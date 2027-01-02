-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.ConeData
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set Real Filter Metric
open scoped ENNReal NNReal Topology

set_option autoImplicit false

namespace Cone

/-- Truncate the power series on a disk strictly inside the disk of analyticity. -/
private theorem polynomial_on_disk {f : ℂ → ℂ} {r ε : ℝ} (hr : 1 < r)
    (hf : DifferentiableOn ℂ f (closedBall 0 r)) (he : 0 < ε) :
    ∃ P : Polynomial ℂ, ∀ z : ℂ, ‖z‖ ≤ 1 → ‖f z - P.eval z‖ ≤ ε := by
  obtain ⟨s,hs,hsr⟩ := exists_between hr
  lift r to ℝ≥0 using (zero_le_one.trans hr.le)
  lift s to ℝ≥0 using (zero_le_one.trans hs.le)
  have hr₀ : 0 < r := by exact_mod_cast (zero_lt_one.trans hr)
  have hsr' : (s : ℝ≥0∞) < r := by exact_mod_cast hsr
  have hu := (hf.hasFPowerSeriesOnBall hr₀).tendstoUniformlyOn hsr'
  obtain ⟨n,hn⟩ := (Metric.tendstoUniformlyOn_iff.mp hu ε he).exists
  let p := cauchyPowerSeries f 0 r
  refine ⟨∑ k ∈ Finset.range n, Polynomial.X ^ k * Polynomial.C (p.coeff k),?_⟩
  intro z hz
  have hz' : z ∈ ball (0 : ℂ) s := by
    rw [mem_ball,dist_zero_right]
    exact hz.trans_lt hs
  simpa only [zero_add,dist_eq_norm,FormalMultilinearSeries.partialSum,
    FormalMultilinearSeries.apply_eq_pow_smul_coeff,smul_eq_mul,Polynomial.eval_finsetSum,
    Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C,p]
    using (hn z hz').le

variable {σ h δ R : ℝ}

/-- The real part of the base is at least σ throughout the closed unit disk. -/
private def stepRoot (σ h : ℝ) (z : ℂ) :=
  ((σ : ℂ) + (1-z)/h) ^ (-(1/2 : ℂ))

private theorem stepRoot_bound (hs : 0 < σ) (hh : 0 < h) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖stepRoot σ h z‖ ≤ 1/√σ := by
  have hb : σ ≤ ‖(σ : ℂ) + (1-z)/h‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [Complex.add_re,Complex.ofReal_re,Complex.div_ofReal_re,Complex.sub_re,Complex.one_re]
    exact le_add_of_nonneg_right
      (div_nonneg (sub_nonneg.mpr ((Complex.re_le_norm z).trans hz)) hh.le)
  rw [stepRoot,show -(1/2 : ℂ) = (↑(-(1/2 : ℝ)) : ℂ) by push_cast; rfl,
    Complex.norm_cpow_real,Real.rpow_neg (norm_nonneg _),← Real.sqrt_eq_rpow,one_div]
  exact inv_anti₀ (Real.sqrt_pos.2 hs) (Real.sqrt_le_sqrt hb)

private theorem stepRoot_polynomial (hs : 0 < σ) (hh : 0 < h) (hd : 0 < δ) :
    ∃ P : Polynomial ℂ, ∀ z : ℂ, ‖z‖ ≤ 1 → ‖stepRoot σ h z - P.eval z‖ ≤ δ := by
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_add_of_pos_right (1 : ℝ) (mul_pos hs hh))
  refine polynomial_on_disk hr ?_ hd
  intro z hz
  rw [mem_closedBall,dist_zero_right] at hz
  have hbase : DifferentiableAt ℂ (fun w : ℂ => (σ : ℂ) + (1-w)/h) z := by fun_prop
  refine (hbase.cpow_const (Or.inl ?_)).differentiableWithinAt
  rw [Complex.add_re,Complex.ofReal_re,Complex.div_ofReal_re,Complex.sub_re,Complex.one_re]
  rw [← neg_lt_iff_pos_add',lt_div_iff₀ hh]
  linarith only [Complex.re_le_norm z,hz,hr']

/-- The extended slope removes the singularity at step size zero, giving
joint continuity there, including at frequency zero. -/
private theorem stepRoot_approx (hs : 0 < σ) (hd : 0 < δ) (R : ℝ≥0) :
    ∃ h : ℝ, 0 < h ∧ ∀ x : ℝ, |x| ≤ R →
      ‖branch σ x - stepRoot σ h (Complex.exp (Complex.I * (h*x : ℝ)))‖ ≤ δ := by
  let a : ℝ × ℝ → ℂ := fun p => Complex.I * (p.1*p.2 : ℝ)
  let b : ℝ × ℝ → ℂ := fun p =>
    (σ : ℂ) - Complex.I * p.2 * dslope Complex.exp 0 (a p)
  have hb (x : ℝ) : b (0,x) = (σ : ℂ) - Complex.I * x := by simp [b,a]
  have hev : ∀ᶠ h : ℝ in 𝓝 0, ∀ x ∈ Icc (-(R:ℝ)) R,
      ‖branch σ x - b (h,x) ^ (-(1/2 : ℂ))‖ < δ := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually ?_
    intro x _
    have ha : ContinuousAt a (0,x) := by unfold a; fun_prop
    have hc : ContinuousAt (dslope Complex.exp 0) (a (0,x)) := by simp [a]
    have hds : ContinuousAt (fun p => dslope Complex.exp 0 (a p)) (0,x) := hc.comp ha
    have hcb : ContinuousAt b (0,x) := by
      unfold b
      exact continuousAt_const.sub (ContinuousAt.mul (by fun_prop) hds)
    have hslit : (σ : ℂ) - Complex.I * x ∈ Complex.slitPlane :=
      Or.inl (by simpa using hs)
    have hc₁ : ContinuousAt (fun p : ℝ × ℝ => branch σ p.2) (0,x) := by
      unfold branch
      exact ContinuousAt.cpow (by fun_prop) continuousAt_const hslit
    have hc₂ : ContinuousAt (fun p => b p ^ (-(1/2 : ℂ))) (0,x) :=
      hcb.cpow continuousAt_const (by rw [hb]; exact hslit)
    exact ((hc₁.sub hc₂).norm).eventually (gt_mem_nhds (by simpa [hb,branch] using hd))
  have hpos : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  obtain ⟨h,hh,hx⟩ := (hpos.and (hev.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨h,hh,?_⟩
  intro x hxr
  have he := sub_smul_dslope Complex.exp 0 (a (h,x))
  rw [sub_zero,smul_eq_mul,Complex.exp_zero] at he
  have hq : (1 - Complex.exp (a (h,x))) / (h : ℂ) =
      -(Complex.I * x * dslope Complex.exp 0 (a (h,x))) := by
    rw [← neg_sub,← he,div_eq_iff (Complex.ofReal_ne_zero.mpr hh.ne')]
    simp only [a,Complex.ofReal_mul]
    ring
  have heq : stepRoot σ h (Complex.exp (a (h,x))) = b (h,x) ^ (-(1/2 : ℂ)) := by
    rw [stepRoot,hq,← sub_eq_add_neg]
  rw [show Complex.I * (h*x : ℝ) = a (h,x) by rfl,heq]
  exact (hx x (abs_le.mp hxr)).le

/-- Bounded polynomial approximation of the inverse square root on a finite
frequency interval using positive steps. -/
theorem branch_approx (hs : 0 < σ) (hd : 0 < δ) (hr : 0 < R) :
    ∃ (h : ℝ) (P : Polynomial ℂ), 0 < h ∧ (∀ z : ℂ, ‖z‖ ≤ 1 → ‖P.eval z‖ ≤ 4/√σ + 1) ∧
      ∀ x : ℝ, |x| ≤ R → ‖branch σ x - P.eval (Complex.exp (Complex.I * (h*x : ℝ)))‖ ≤ δ := by
  obtain ⟨h,hh,hx⟩ := stepRoot_approx hs (half_pos hd) ⟨R,hr.le⟩
  obtain ⟨P,hP⟩ := stepRoot_polynomial hs hh (lt_min (half_pos hd) zero_lt_one)
  refine ⟨h,P,hh,?_,?_⟩
  · intro z hz
    refine (norm_le_norm_add_norm_sub (stepRoot σ h z) (P.eval z)).trans
      (add_le_add ((stepRoot_bound hs hh hz).trans ?_) ((hP z hz).trans (min_le_right _ _)))
    exact div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)
  · intro x hxr
    let z := Complex.exp (Complex.I * (h*x : ℝ))
    have hz : ‖z‖ ≤ 1 := (Complex.norm_exp_I_mul_ofReal _).le
    rw [← dist_eq_norm]
    refine (dist_triangle _ (stepRoot σ h z) _).trans ?_
    rw [dist_eq_norm,dist_eq_norm]
    exact (add_le_add (hx x hxr) ((hP z hz).trans (min_le_left _ _))).trans_eq
      (add_halves δ)

end Cone

end DrumProof.Grid.Frequency
