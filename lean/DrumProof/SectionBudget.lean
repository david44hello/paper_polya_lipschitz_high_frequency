-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.GridIntegral
public import DrumProof.SliceVolume
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid
open MeasureTheory Set Filter
open scoped ENNReal

set_option autoImplicit false

/-- A single integrable budget controls all measurable sets in almost every section
on which the volume of disagreeing translations is at least `a`. -/
theorem section_budget (d : ℕ) (H : ℝ) {a : ℝ} (ha : 0 < a) :
    ∃ B : ℝ, 0 < B ∧ ∀ {F : Set (E d)} (hF : Drum F) {e : E d}, ‖e‖ = 1 →
      ∀ f : Frame e, ∃ p : ℝ → ℝ, (∀ t, 0 ≤ p t) ∧ Integrable p ∧
        (∫ t, p t) ≤ B * transverse F e 1 ∧
        ∀ᵐ t : ℝ, ∀ D : Set (E (d-1)), MeasurableSet D →
          (∀ y ∈ D, ENNReal.ofReal a ≤ volume {q | ((t,y),q) ∈ disagreements F f H}) →
          volume D ≠ ⊤ ∧ vol D ≤ p t := by
  have hv := vol_nonneg (shifts (d-1) H)
  refine ⟨(steps d H : ℝ) * vol (shifts (d-1) H) / a + 1, by positivity, ?_⟩
  intro F hF e he f
  let g : ProductSpace d → ℝ≥0∞ := fun z => volume {q | (z,q) ∈ disagreements F f H}
  let s : ℝ → ℝ≥0∞ := fun t => ∫⁻ y, g (t,y)
  have hm := disagreements_measurable hF.1 f H
  have hg : Measurable g := measurable_measure_prodMk_left hm
  have hs : Measurable s := hg.lintegral_prod_right'
  have hmass : (∫⁻ t, s t) = volume (disagreements F f H) := by
    rw [Measure.volume_eq_prod (ProductSpace d) (E (d-1)), Measure.prod_apply hm]
    exact (lintegral_prod g hg.aemeasurable).symm
  have hub := hmass.le.trans (error_upper hF he H f)
  have hfin := ENNReal.mul_ne_top
    (ENNReal.ofReal_ne_top (r := (steps d H : ℝ) * transverse F e 1)) (shifts_finite (d-1) H)
  have hint := ne_top_of_le_ne_top hfin hub
  have hae := ae_lt_top hs hint
  refine ⟨fun t => (s t).toReal / a, fun t => div_nonneg ENNReal.toReal_nonneg ha.le,
    (integrable_toReal_of_lintegral_ne_top hs.aemeasurable hint).div_const a, ?_, ?_⟩
  · have ht := transverse_nn hF.2.2 e
    have hreal := ENNReal.toReal_mono hfin hub
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hreal
    rw [integral_div, integral_toReal hs.aemeasurable hae]
    refine (div_le_div_of_nonneg_right hreal ha.le).trans ?_
    rw [add_mul, one_mul, vol]
    exact le_trans (le_of_eq (by ring)) (le_add_of_nonneg_right ht)
  filter_upwards [hae] with t ht
  intro D hD hlarge
  have hle : ENNReal.ofReal a * volume D ≤ s t := by
    rw [← lintegral_indicator_const hD]
    refine lintegral_mono fun y => ?_
    by_cases hy : y ∈ D
    · rw [indicator_of_mem hy]
      exact hlarge y hy
    · rw [indicator_of_notMem hy]
      exact zero_le
  constructor
  · intro htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr ha).ne'] at hle
    exact ht.not_ge hle
  · have hreal := ENNReal.toReal_mono ht.ne hle
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha.le] at hreal
    exact (le_div_iff₀' ha).mpr hreal

end DrumProof.Grid
