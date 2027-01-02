-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.LocalWindow
public import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

namespace Local
open Polynomial

/-- On the arc near one, real coefficients at frequencies at least `K`
approximate the constant one uniformly. -/
theorem predictor {a : ℝ} (ha : 0 < a) (K : ℕ) :
    ∃ (s : Finset ℕ) (c : ℕ → ℝ), (∀ i ∈ s, K ≤ i) ∧
      ∀ z : ℂ, ‖z‖ = 1 → ‖1-z‖ ≤ 1/2 → ‖1 - ∑ i ∈ s, (c i : ℂ)*z^i‖ ≤ a := by
  have hc : ContinuousAt (fun w : ℂ => 1 - (1-w)^K) 0 := by fun_prop
  obtain ⟨δ,hδ,hsmall⟩ := Metric.continuousAt_iff.mp hc a ha
  obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one hδ (show (1:ℝ)/2 < 1 by norm_num)
  let q : ℝ[X] := 1 - (1-X)^N
  have hq : X ∣ q := by
    rw [X_dvd_iff,coeff_zero_eq_eval_zero]
    simp only [q,eval_sub,eval_one,eval_pow,eval_X,sub_zero,one_pow,sub_self]
  let p := q^K
  refine ⟨p.support,p.coeff,?_,?_⟩
  · intro i hi
    exact le_of_not_gt fun h => (mem_support_iff.mp hi)
      (X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd hq K) i h)
  intro z _ hz
  have he : (∑ i ∈ p.support, (p.coeff i : ℂ)*z^i) = (1 - (1-z)^N)^K := by
    calc
      _ = p.eval₂ (algebraMap ℝ ℂ) z := by rw [eval₂_eq_sum,Polynomial.sum_def]; rfl
      _ = _ := by simp [p,q,eval₂_pow]
  have hw : dist ((1-z)^N) 0 < δ := by
    rw [dist_zero_right,norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) hz N).trans_lt hN
  rw [he]
  simpa only [sub_zero,one_pow,sub_self,dist_zero_right] using (hsmall hw).le

end Local

end DrumProof.Grid.Frequency
