-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.InverseBand
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open MeasureTheory Set Real Filter Metric
open scoped ENNReal FourierTransform RealInnerProductSpace

variable {m : ℕ} {S : Set (E m)} {u : E m → ℝ}

def middle (m : ℕ) : Set (E m) := {ξ | 1 < ‖ξ‖^2 ∧ ‖ξ‖^2 < 2}
def above (m : ℕ) : Set (E m) := {ξ | 2 ≤ ‖ξ‖^2}

theorem middle_meas (m : ℕ) : MeasurableSet (middle m) :=
  (measurableSet_lt measurable_const (measurable_norm.pow_const 2)).inter
    (measurableSet_lt (measurable_norm.pow_const 2) measurable_const)

theorem above_meas (m : ℕ) : MeasurableSet (above m) :=
  measurableSet_le measurable_const (measurable_norm.pow_const 2)

theorem inverse_congr {g h : E m → ℂ} (he : g =ᵐ[volume] h) : inverse g = inverse h := by
  ext y
  rw [inverse_formula,inverse_formula,Real.fourier_congr_ae he]

theorem split_spectrum (u : E m → ℝ) :
    amplitude u =ᵐ[volume] (ball 0 1).indicator (amplitude u) +
      (middle m).indicator (amplitude u) + (above m).indicator (amplitude u) := by
  have hz : ∀ᵐ ξ : E m, ξ ∉ sphere 0 1 :=
    ae_iff.mpr (by
      simpa only [not_not,Set.ofPred_mem_eq] using Measure.addHaar_sphere_of_ne_zero (volume : Measure (E m)) 0 one_ne_zero)
  filter_upwards [hz] with ξ hξ
  simp only [mem_sphere,dist_zero_right] at hξ
  have hn := norm_nonneg ξ
  simp only [Pi.add_apply,Set.indicator,middle,above,mem_ofPred_eq,mem_ball_zero_iff]
  rcases lt_or_gt_of_ne hξ with h|h
  · have hl : ‖ξ‖^2 < 1 := by nlinarith
    simp [h,not_lt.mpr hl.le,not_le.mpr (show ‖ξ‖^2 < 2 by linarith)]
  have hh : 1 < ‖ξ‖^2 := by nlinarith
  rcases lt_or_ge (‖ξ‖^2) 2 with h'|h'
  · simp [not_lt.mpr h.le,hh,h',not_le.mpr h']
  simp [not_lt.mpr h.le,not_lt.mpr h',h']

theorem three_bands (hu : u ∈ testFunctions S) :
    u = low u + portion (middle m) u + portion (above m) u := by
  have hi := amplitude_integrable hu
  have h : u = inverse (amplitude u) := funext fun y => (reconstruct hu y).symm
  rw [low_portion]
  conv_lhs => rw [h,inverse_congr (split_spectrum u),
    inverse_add ((hi.indicator measurableSet_ball).add (hi.indicator (middle_meas m)))
      (hi.indicator (above_meas m)),
    inverse_add (hi.indicator measurableSet_ball) (hi.indicator (middle_meas m))]
  rfl

theorem f_le_weight (t : ℝ) : f t ≤ weight t :=
  le_add_of_nonneg_right (le_max_right _ _)

theorem weight_nonneg (t : ℝ) : 0 ≤ weight t :=
  (sqrt_nonneg _).trans (f_le_weight t)

theorem mass_low_le (hu : u ∈ testFunctions S) : multiplier f u ≤ multiplier weight u := by
  have := spectrum_finite hu
  have he := (spectrum_moment hu).1
  unfold multiplier
  rw [← spectrum_integral hu (b := f) (by unfold f; fun_prop),
    ← spectrum_integral hu (b := weight) (by unfold weight high f; fun_prop)]
  exact integral_mono (integrable_f he) ((integrable_f he).add (integrable_high he)) f_le_weight

theorem above_cost (hu : u ∈ testFunctions S) :
    (∫ y, portion (above m) u y ^ 2) ≤ multiplier weight u := by
  have hi := weight_integrable hu
  refine (portion_energy hu (above_meas m)).2.trans (le_trans ?_
    (setIntegral_le_integral (s := above m) hi (Eventually.of_forall fun _ =>
      mul_nonneg (weight_nonneg _) (sq_nonneg _))))
  apply setIntegral_mono_on (amplitude_mass hu).1.norm.integrable_sq.integrableOn
    hi.integrableOn (above_meas m)
  intro ξ hξ
  apply le_mul_of_one_le_left (sq_nonneg _)
  have hh : 2 ≤ ‖ξ‖^2 := hξ
  exact le_add_of_nonneg_of_le (sqrt_nonneg _)
    ((show 1 ≤ ‖ξ‖^2-1 by linarith).trans (le_max_left _ _))

/-- Restrict to Z, which may include deleted sets outside the open section.
The low band is already controlled by the linear conditions. -/
theorem exceptional_mass (hu : u ∈ testFunctions S) (Z : Set (E m)) {G γ : ℝ}
    (hg : 0 < γ) (hg' : γ ≤ 1)
    (hG : G^2 = multiplier weight u + γ*(∫ y in Z, portion (middle m) u y ^ 2))
    (hl : (∫ y in Z, low u y ^ 2) ≤ multiplier f u) :
    γ * (∫ y in Z, u y ^ 2) ≤ 9*G^2 := by
  have hm := (portion_energy hu (middle_meas m)).1
  have hh := (portion_energy hu (above_meas m)).1
  have hi : Integrable (fun y => low u y ^ 2) := by
    rw [low_portion]
    exact (portion_energy hu measurableSet_ball).1
  have hu' : Integrable (fun y => u y ^ 2) :=
    (show Continuous (fun x => u x ^ 2) from hu.1.continuous.pow 2).integrable_of_hasCompactSupport
      (hu.2.1.comp_left (g := fun t : ℝ => t^2) (by norm_num))
  have hs := integral_mono (hu'.integrableOn (s := Z))
    (((hi.add hm).add hh).const_mul (3:ℝ)).integrableOn (fun y => by
      have he := congrFun (three_bands hu) y
      simp only [Pi.add_apply] at he ⊢
      rw [he]
      simpa only [Real.norm_eq_abs,sq_abs] using
        three_term_bound (low u y) (portion (middle m) u y) (portion (above m) u y))
  simp only [Pi.add_apply] at hs
  have hsum : Integrable (fun y => low u y ^ 2 + portion (middle m) u y ^ 2) := hi.add hm
  rw [integral_const_mul,integral_add hsum.integrableOn hh.integrableOn,
    integral_add hi.integrableOn hm.integrableOn] at hs
  have ha := (setIntegral_le_integral (s := Z) hh (Eventually.of_forall fun _ => sq_nonneg _)).trans
    (above_cost hu)
  have hn : 0 ≤ ∫ y in Z, portion (middle m) u y ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hw : 0 ≤ multiplier weight u := integral_nonneg fun _ =>
    mul_nonneg (weight_nonneg _) (sq_nonneg _)
  have hsmall := mul_le_mul_of_nonneg_left hs hg.le
  change γ * (∫ y in Z, u y ^ 2) ≤ _ at hsmall
  linarith only [hG,hsmall,hw,
    mul_le_mul_of_nonneg_left (hl.trans (mass_low_le hu)) hg.le,
    mul_le_mul_of_nonneg_left ha hg.le,mul_le_mul_of_nonneg_right hg' hw,mul_nonneg hg.le hn]

end DrumProof.Grid.Frequency
