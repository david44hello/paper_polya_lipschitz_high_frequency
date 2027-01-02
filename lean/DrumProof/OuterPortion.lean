-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.AxialDerivative
public import DrumProof.ThreeBands
public import DrumProof.OpeningRestriction
public import DrumProof.AxialSections
import Mathlib.Tactic

set_option autoImplicit false

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped InnerProductSpace

variable {m : ℕ} {S : Set (E m)} {u : E m → ℝ} {e : E m} {R : ℝ}

theorem outer_meas (m : ℕ) (R : ℝ) : MeasurableSet {ξ : E m | R < ‖ξ‖} :=
  measurableSet_lt measurable_const measurable_norm

/-- The same outer kinetic energy controls the scaled mass and every unit derivative. -/
private theorem outer_spectral_energy (hR : 2 ≤ R) (hu : u ∈ testFunctions S) :
    (∫ ξ in {ξ : E m | R < ‖ξ‖}, ‖ξ‖^2 * ‖amplitude u ξ‖^2) ≤
      4 * multiplier weight u := by
  have hi := weight_integrable hu
  have hw := setIntegral_le_integral (s := {ξ : E m | R < ‖ξ‖}) hi
    (Eventually.of_forall fun _ => mul_nonneg (weight_nonneg _) (sq_nonneg _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 4))
  rw [← integral_const_mul]
  apply setIntegral_mono_on (amplitude_energy hu).1.integrableOn
    (hi.const_mul 4).integrableOn (outer_meas m R)
  intro ξ hξ
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hx : 2 ≤ ‖ξ‖ := hR.trans (le_of_lt hξ)
  have hl : ‖ξ‖^2 - 1 ≤ weight (‖ξ‖^2) :=
    le_add_of_nonneg_of_le (sqrt_nonneg _) (le_max_left _ _)
  nlinarith

theorem outer_portion_mass (hR : 2 ≤ R) (hu : u ∈ testFunctions S) :
    R^2 * (∫ x, portion {ξ : E m | R < ‖ξ‖} u x ^ 2) ≤ 4 * multiplier weight u := by
  have hp := (portion_energy hu (outer_meas m R)).2
  refine (mul_le_mul_of_nonneg_left hp (sq_nonneg R)).trans
    (le_trans ?_ (outer_spectral_energy hR hu))
  rw [← integral_const_mul]
  apply setIntegral_mono_on ((amplitude_mass hu).1.norm.integrable_sq.const_mul (R^2)).integrableOn
    (amplitude_energy hu).1.integrableOn (outer_meas m R)
  intro ξ hξ
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith : 0 ≤ R) (le_of_lt hξ) 2)
    (sq_nonneg _)

theorem outer_portion_along (hR : 2 ≤ R) (he : ‖e‖ = 1) (hu : u ∈ testFunctions S) :
    (∫ x, portion {ξ : E m | R < ‖ξ‖} (along e u) x ^ 2) ≤ 4 * multiplier weight u := by
  have hd := along_test e hu
  refine (portion_energy hd (outer_meas m R)).2.trans (le_trans ?_ (outer_spectral_energy hR hu))
  apply setIntegral_mono_on (amplitude_mass hd).1.norm.integrable_sq.integrableOn
    (amplitude_energy hu).1.integrableOn (outer_meas m R)
  intro ξ _
  rw [along_spectrum e hu]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  simpa only [he,mul_one,sq_abs] using
    pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm ξ e) 2

theorem finiteOutput_portion (R : ℝ) (u : E m → ℝ) :
    finiteOutput volume (normal m) R (fun (y ξ : E m) => ⟪ξ,y⟫_ℝ) (amplitude u) =
      portion (finiteBand R) u := by
  funext y
  unfold finiteOutput portion inverse evaluate
  rw [← integral_indicator (finite_measurable R)]
  apply congrArg Complex.re
  congr 1
  funext ξ
  by_cases hx : ξ ∈ finiteBand R <;> simp [hx]

/-- Split the inverse transform with the phase used by the physical restriction maps. -/
theorem split_finite_middle_outer (hR : 2 ≤ R) (hu : u ∈ testFunctions S) (y : E m) :
    u y = finiteOutput volume (normal m) R (fun (y ξ : E m) => ⟪ξ,y⟫_ℝ) (amplitude u) y +
      portion (middle m) u y + portion {ξ : E m | R < ‖ξ‖} u y := by
  have hs : amplitude u =ᵐ[volume] (finiteBand R).indicator (amplitude u) +
      (middle m).indicator (amplitude u) + {ξ : E m | R < ‖ξ‖}.indicator (amplitude u) := by
    filter_upwards [split_spectrum u] with ξ hξ
    refine hξ.trans ?_
    simp only [Pi.add_apply,Set.indicator,mem_ball_zero_iff,finiteBand,above,mem_ofPred_eq]
    rcases lt_or_ge R ‖ξ‖ with h|h
    · have ha : 2 ≤ ‖ξ‖^2 := by nlinarith
      simp [ha,h,not_le.mpr h,show ¬ ‖ξ‖ < 1 by linarith]
    by_cases ha : 2 ≤ ‖ξ‖^2
    · have hn : ¬ ‖ξ‖ < 1 := by nlinarith [norm_nonneg ξ]
      simp [ha,h,hn,not_lt.mpr h,add_comm]
    simp [ha,not_lt.mpr h]
  have hi := amplitude_integrable hu
  have hf := hi.indicator (finite_measurable R)
  have hm := hi.indicator (middle_meas m)
  have h := inverse_congr hs
  rw [inverse_add (hf.add hm) (hi.indicator (outer_meas m R)),inverse_add hf hm] at h
  rw [finiteOutput_portion]
  exact (reconstruct hu y).symm.trans (congrFun h y)

theorem split_finite_middle_outer_comm (hR : 2 ≤ R) (hu : u ∈ testFunctions S) (y : E m) :
    u y = finiteOutput volume (normal m) R (fun (y ξ : E m) => ⟪y,ξ⟫_ℝ) (amplitude u) y +
      portion (middle m) u y + portion {ξ : E m | R < ‖ξ‖} u y := by
  rw [show (fun (y ξ : E m) => ⟪y,ξ⟫_ℝ) = (fun y ξ => ⟪ξ,y⟫_ℝ) by
    funext y ξ
    rw [real_inner_comm]]
  exact split_finite_middle_outer hR hu y

end DrumProof.Grid.Frequency
