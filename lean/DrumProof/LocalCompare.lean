-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.LocalWindow
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

namespace Local
open scoped symmDiff
variable {m : ℕ} {S D E₀ : Set (E m)} {x v : E m} {r R a t c w ρ : ℝ}


theorem compare (T A : Operator m) (u : RealSpace m) (x : E m) (R : ℝ) :
    cost T R u x ≤ 4*cost A R u x +
      4*‖T-A‖^2*‖cut x R u‖^2 + 4*‖cut x R ((T-A) u)‖^2 := by
  let v := cut x R u
  have he : T v - cut x R (T u) =
      A v - cut x R (A u) + (T-A) v - cut x R ((T-A) u) := by
    change _ = A v - cut x R (A u) + (T v - A v) - cut x R (T u - A u)
    rw [map_sub]
    abel
  have h := norm_sub_le (A v - cut x R (A u) + (T-A) v) (cut x R ((T-A) u))
  rw [← he] at h
  have hl := h.trans (add_le_add (norm_add_le _ _) le_rfl)
  have h₀ := pow_le_pow_left₀ (norm_nonneg _) hl 2
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) ((T-A).le_opNorm v) 2
  rw [mul_pow] at h₁
  change ‖T v - cut x R (T u)‖^2 ≤ 4*‖A v - cut x R (A u)‖^2 +
    4*‖T-A‖^2*‖v‖^2 + 4*‖cut x R ((T-A) u)‖^2
  linarith only [h₀,h₁,sq_nonneg (‖A v - cut x R (A u)‖ - ‖(T-A) v‖),
    sq_nonneg (‖A v - cut x R (A u)‖ + ‖(T-A) v‖ - ‖cut x R ((T-A) u)‖),
    sq_nonneg ‖cut x R ((T-A) u)‖]

theorem shell (m : ℕ) [NeZero m] (C : ℝ) (ha : 0 < a) (ht : 0 < t) :
    ∃ R₀ : ℝ, 2*a < R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      C*(vol (ball (0:E m) (R+a)) - vol (ball (0:E m) (R-a))) ≤
        t * vol (ball (0:E m) R) := by
  have h : Tendsto (fun R : ℝ => a/R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hlim : Tendsto (fun R : ℝ => C*((1+a/R)^m-(1-a/R)^m)) atTop (𝓝 0) := by
    simpa using (((h.const_add 1).pow m).sub ((h.const_sub 1).pow m)).const_mul C
  obtain ⟨R₀,hh⟩ := eventually_atTop.1 ((eventually_gt_atTop (2*a)).and
    (hlim.eventually_lt_const ht))
  refine ⟨R₀,(hh R₀ le_rfl).1,?_⟩
  intro R hr
  obtain ⟨hl,hh'⟩ := hh R hr
  have hp : 0 < R := by linarith
  have hm := Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  rw [Slice.ball_volume hm (by positivity),Slice.ball_volume hm (by linarith : 0 ≤ R-a),
    Slice.ball_volume hm hp.le]
  have he₁ : R+a = (1+a/R)*R := by field_simp
  have he₂ : R-a = (1-a/R)*R := by field_simp
  rw [he₁,he₂,mul_pow,mul_pow]
  linarith only [mul_le_mul_of_nonneg_right hh'.le (mul_nonneg (vol_nonneg (ball (0:E m) 1))
    (pow_nonneg hp.le m))]

end Local

end DrumProof.Grid.Frequency
