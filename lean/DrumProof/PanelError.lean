-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic

@[expose] public noncomputable section

namespace DrumProof.PanelError

open Filter Metric Polynomial

theorem geometric_tail {u : ℕ → ℂ} {w : ℂ} {M : ℝ}
    (n : ℕ) (hs : HasSum u w)
    (hu : ∀ j : ℕ, ‖u j‖ ≤ M * (2 / 3 : ℝ) ^ j) :
    ‖w - ∑ j ∈ Finset.range (n + 1), u j‖ ≤
      3 * M * (2 / 3 : ℝ) ^ (n + 1) := by
  have hM : 0 ≤ M := by
    simpa using (norm_nonneg (u 0)).trans (hu 0)
  have hfinite (m : ℕ) (hm : n + 1 ≤ m) :
      ‖(∑ j ∈ Finset.range m, u j) -
        ∑ j ∈ Finset.range (n + 1), u j‖ ≤
      3 * M * (2 / 3 : ℝ) ^ (n + 1) -
        3 * M * (2 / 3 : ℝ) ^ m := by
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m _ ih =>
      rw [Finset.sum_range_succ, add_sub_right_comm]
      refine (norm_add_le _ _).trans ((add_le_add ih (hu m)).trans ?_)
      apply le_of_eq
      rw [pow_succ (2 / 3 : ℝ) m]
      ring
  refine le_of_tendsto
    (hs.tendsto_sum_nat.sub_const (∑ j ∈ Finset.range (n + 1), u j)).norm ?_
  filter_upwards [eventually_ge_atTop (n + 1)] with m hm
  exact (hfinite m hm).trans (sub_le_self _ (by positivity))

private theorem ofReal_offset (x : ℝ) :
    ((x - 3 / 2 : ℝ) : ℂ) = (x : ℂ) - 3 / 2 := by
  simp

private theorem panel_distance {x : ℝ} (hx : x ∈ Set.Icc (1 : ℝ) 2) :
    ‖(x : ℂ) - 3 / 2‖ ≤ (1 / 2 : ℝ) := by
  rw [← ofReal_offset, Complex.norm_real, Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩

private theorem exists_partial_polynomial (a : ℕ → ℂ) (n : ℕ) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ n ∧
      ∀ x : ℝ, P.eval x =
        (∑ j ∈ Finset.range (n + 1), a j * ((x : ℂ) - 3 / 2) ^ j).re := by
  induction n with
  | zero =>
    refine ⟨C (a 0).re, by simp, ?_⟩
    intro x
    simp
  | succ n ih =>
    obtain ⟨P, hdeg, heval⟩ := ih
    refine ⟨P + C (a (n + 1)).re * (X - C (3 / 2 : ℝ)) ^ (n + 1), ?_, ?_⟩
    · refine (natDegree_add_le _ _).trans
        (max_le (hdeg.trans (Nat.le_succ n)) ?_)
      refine natDegree_mul_le.trans ?_
      simp [natDegree_pow]
    · intro x
      rw [Finset.sum_range_succ, Complex.add_re, eval_add, heval x]
      congr 1
      rw [eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_C,
        ← ofReal_offset x, ← Complex.ofReal_pow, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

theorem exists_panel_polynomial_of_series
    (f : ℂ → ℂ) (M : ℝ) (n : ℕ) (a : ℕ → ℂ)
    (ha : ∀ j : ℕ, ‖a j‖ ≤ M / (3 / 4 : ℝ) ^ j)
    (hs : ∀ z ∈ ball (3 / 2 : ℂ) (3 / 4 : ℝ),
      HasSum (fun j : ℕ => a j * (z - 3 / 2) ^ j) (f z)) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ n ∧
      ∀ x ∈ Set.Icc (1 : ℝ) 2,
        ‖(f x).re - P.eval x‖ ≤ 3 * M * (2 / 3 : ℝ) ^ (n + 1) := by
  obtain ⟨P, hdeg, heval⟩ := exists_partial_polynomial a n
  refine ⟨P, hdeg, ?_⟩
  intro x hx
  have hdist := panel_distance hx
  have hz : (x : ℂ) ∈ ball (3 / 2 : ℂ) (3 / 4 : ℝ) := by
    rw [mem_ball, dist_eq_norm]
    exact lt_of_le_of_lt hdist (by norm_num)
  rw [heval x, ← Complex.sub_re, Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans (geometric_tail n (hs x hz) ?_)
  intro j
  rw [norm_mul, norm_pow]
  calc
    ‖a j‖ * ‖(x : ℂ) - 3 / 2‖ ^ j
        ≤ (M / (3 / 4 : ℝ) ^ j) * (1 / 2 : ℝ) ^ j :=
      mul_le_mul (ha j)
        (pow_le_pow_left₀ (norm_nonneg _) hdist j)
        (by positivity) ((norm_nonneg _).trans (ha j))
    _ = M * (2 / 3 : ℝ) ^ j := by
      rw [show (2 / 3 : ℝ) = (1 / 2) / (3 / 4) by norm_num, div_pow (1/2:ℝ) (3/4) j]
      ring

theorem exists_panel_polynomial
    (f : ℂ → ℂ) (M : ℝ) (n : ℕ)
    (hf : AnalyticOnNhd ℂ f (closedBall (3 / 2 : ℂ) (3 / 4 : ℝ)))
    (hM : ∀ z ∈ closedBall (3 / 2 : ℂ) (3 / 4 : ℝ), ‖f z‖ ≤ M) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ n ∧
      ∀ x ∈ Set.Icc (1 : ℝ) 2,
        ‖(f x).re - P.eval x‖ ≤ 3 * M * (2 / 3 : ℝ) ^ (n + 1) := by
  have hR : (0 : ℝ) < 3 / 4 := by norm_num
  have hdclosed :
      DifferentiableOn ℂ f (closedBall (3 / 2 : ℂ) (3 / 4 : ℝ)) :=
    fun z hz => (hf z hz).differentiableAt.differentiableWithinAt
  have hd : DifferentiableOn ℂ f (ball (3 / 2 : ℂ) (3 / 4 : ℝ)) :=
    hdclosed.mono ball_subset_closedBall
  have hdc : DiffContOnCl ℂ f (ball (3 / 2 : ℂ) (3 / 4 : ℝ)) :=
    ⟨hd, hdclosed.continuousOn.mono
      (closure_minimal ball_subset_closedBall isClosed_closedBall)⟩
  have hcircle : ∀ z ∈ sphere (3 / 2 : ℂ) (3 / 4 : ℝ), ‖f z‖ ≤ M := by
    intro z hz
    exact hM z (mem_closedBall.mpr (mem_sphere.mp hz).le)
  refine exists_panel_polynomial_of_series f M n
    (fun j => iteratedDeriv j f (3 / 2 : ℂ) / (j.factorial : ℂ)) ?_ ?_
  · intro j
    have hj := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
      j hR hdc hcircle
    have hfac : 0 < (j.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos j
    rw [norm_div, Complex.norm_natCast]
    refine (div_le_div_of_nonneg_right hj hfac.le).trans (le_of_eq ?_)
    field_simp
  · intro z hz
    simpa only [smul_eq_mul, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
      using Complex.hasSum_taylorSeries_on_ball hd hz

end DrumProof.PanelError
