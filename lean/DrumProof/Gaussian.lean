-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology

open Real

def heatDensity (d : ℕ) := exp ((d:ℝ) / 2) * (2 * π * d) ^ (-(d:ℝ) / 2)
def overlapLimit (d : ℕ) := weyl d / (4 * heatDensity d)

theorem heatDensity_pos {d : ℕ} (hd : 1 ≤ d) : 0 < heatDensity d := by
  have hp : (0 : ℝ) < d := by exact_mod_cast hd
  unfold heatDensity
  positivity

/-- Gaussian majorization of the indicator of the unit frequency ball. -/
theorem ball_gaussian {d : ℕ} {b : ℝ} (hb : 0 < b) :
    vol (Metric.ball (0 : E d) 1) ≤ exp b * (π/b) ^ ((d:ℝ)/2) := by
  let B := Metric.ball (0 : E d) 1
  let g := fun x : E d => exp (-b * ‖x‖^2)
  have hi : (∫ x, g x) = (π/b)^((d:ℝ)/2) := by
    simpa only [finrank_euclideanSpace_fin] using
      GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E d) hb
  have hg : Integrable g := by
    by_contra hn
    rw [integral_undef hn] at hi
    exact (show 0 < (π/b)^((d:ℝ)/2) by positivity).ne hi
  calc
    vol B = ∫ _x in B, (1:ℝ) := by rw [setIntegral_const,smul_eq_mul,mul_one]; rfl
    _ ≤ ∫ x in B, exp b * g x := by
      refine setIntegral_mono_on (integrableOn_const (by exact measure_ball_lt_top.ne))
        (hg.const_mul _).integrableOn Metric.isOpen_ball.measurableSet ?_
      intro x hx
      have hn : ‖x‖ < 1 := by simpa [B,Metric.mem_ball] using hx
      have ht : ‖x‖^2 ≤ 1 := by nlinarith [norm_nonneg x]
      unfold g
      rw [← exp_add,one_le_exp_iff]
      nlinarith
    _ ≤ ∫ x, exp b * g x := setIntegral_le_integral (hg.const_mul _)
      (Eventually.of_forall fun _ => (mul_pos (exp_pos _) (exp_pos _)).le)
    _ = _ := by rw [integral_const_mul,hi]

theorem weyl_le_heat {d : ℕ} (hd : 1 ≤ d) : weyl d ≤ heatDensity d := by
  have hp : (0 : ℝ) < d := by exact_mod_cast hd
  have hb : 0 < (d:ℝ)/2 := by positivity
  rw [weyl,div_le_iff₀ (by positivity)]
  refine (ball_gaussian hb).trans_eq ?_
  have hpow : (2*π)^d = ((2*π)^2) ^ ((d:ℝ)/2) := by
    rw [← Real.rpow_natCast (2*π) 2, ← Real.rpow_mul (by positivity),
      show (2:ℕ) * ((d:ℝ)/2) = (d:ℝ) by push_cast; ring,Real.rpow_natCast]
  rw [heatDensity,hpow,mul_assoc,neg_div,Real.rpow_neg (by positivity),
    inv_mul_eq_div,← Real.div_rpow (by positivity) (by positivity)]
  congr 2
  field_simp

theorem limit_bounds {d : ℕ} (hd : 1 ≤ d) : 0 < overlapLimit d ∧ overlapLimit d ≤ 1/4 := by
  have h := heatDensity_pos hd
  have hw := weyl_pos d
  unfold overlapLimit
  refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr ?_⟩
  linarith [weyl_le_heat hd]

end DrumProof
