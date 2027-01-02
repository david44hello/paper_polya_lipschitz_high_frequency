-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.Angular
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open MeasureTheory Set Real Filter
open scoped FourierTransform RealInnerProductSpace ENNReal

variable {m : ℕ} {S : Set (E m)} {u : E m → ℝ}

def density (u : E m → ℝ) (ξ : E m) := ENNReal.ofReal (‖amplitude u ξ‖^2)
def spectrum (u : E m → ℝ) :=
  (volume.withDensity (density u)).map (fun ξ => ‖ξ‖^2)

theorem density_meas (hu : u ∈ testFunctions S) : Measurable (density u) :=
  ((amplitude_continuous hu).norm.pow 2).measurable.ennreal_ofReal

theorem spectrum_finite (hu : u ∈ testFunctions S) : IsFiniteMeasure (spectrum u) := by
  have : IsFiniteMeasure (volume.withDensity (density u)) :=
    isFiniteMeasure_withDensity_ofReal (amplitude_mass hu).1.norm.integrable_sq.hasFiniteIntegral
  unfold spectrum
  infer_instance

theorem spectrum_pos (u : E m → ℝ) : ∀ᵐ t ∂spectrum u, 0 ≤ t := by
  unfold spectrum
  rw [ae_map_iff (by fun_prop) (by exact measurableSet_Ici)]
  exact Eventually.of_forall fun _ => sq_nonneg _

theorem spectrum_integral (hu : u ∈ testFunctions S) {b : ℝ → ℝ} (hb : Measurable b) :
    (∫ t, b t ∂spectrum u) = ∫ ξ, b (‖ξ‖^2) * ‖amplitude u ξ‖^2 := by
  rw [spectrum,integral_map (by fun_prop) hb.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (density_meas hu)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [density,ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul,mul_comm]

theorem spectrum_integrable_iff (hu : u ∈ testFunctions S) {b : ℝ → ℝ} (hb : Measurable b) :
    Integrable b (spectrum u) ↔ Integrable (fun ξ => b (‖ξ‖^2) * ‖amplitude u ξ‖^2) := by
  rw [spectrum,integrable_map_measure hb.aestronglyMeasurable (by fun_prop),
    integrable_withDensity_iff_integrable_smul' (density_meas hu)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [density,ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul,mul_comm,Function.comp_apply]

theorem spectrum_mass (hu : u ∈ testFunctions S) : (spectrum u).real univ = mass u := by
  have h := spectrum_integral hu (measurable_const (a := (1:ℝ)))
  simpa only [integral_const,smul_eq_mul,mul_one,one_mul,(amplitude_mass hu).2] using h

theorem spectrum_moment (hu : u ∈ testFunctions S) :
    Integrable (fun t => t) (spectrum u) ∧ (∫ t, t ∂spectrum u) = energy u := by
  have h := amplitude_energy hu
  exact ⟨(spectrum_integrable_iff hu measurable_id).mpr h.1,
    (spectrum_integral hu measurable_id).trans h.2⟩

def multiplier (b : ℝ → ℝ) (u : E m → ℝ) := ∫ ξ, b (‖ξ‖^2) * ‖amplitude u ξ‖^2

theorem weight_integrable (hu : u ∈ testFunctions S) :
    Integrable (fun ξ => weight (‖ξ‖^2) * ‖amplitude u ξ‖^2) := by
  have := spectrum_finite hu
  have h := (spectrum_moment hu).1
  exact (spectrum_integrable_iff hu (b := weight) (by unfold weight high f; fun_prop)).mp
    ((integrable_f h).add (integrable_high h))

/-- The modified form and small-shift comparison for actual smooth trials.
N is the squared output norm times the penalty coefficient. -/
theorem smooth_profile (hu : u ∈ testFunctions S) {γ N L G : ℝ}
    (hG : G^2 = multiplier weight u + N)
    (hL : L = mass u - energy u + γ * multiplier high u - N)
    (hγ : γ ≤ 1/2) (hn : 0 ≤ N) :
    L ≤ multiplier f u ∧ (0 < L → G^2 ≤ 3 * multiplier f u) ∧
      ∀ s : ℝ, 0 < s → s ≤ 1/2 →
        L - multiplier (fun t => f t ^ 2) u - s * multiplier f u ≤ -s*G^2 := by
  have := spectrum_finite hu
  have h (b : ℝ → ℝ) (hb : Measurable b) :
      multiplier b u = ∫ t, b t ∂spectrum u := (spectrum_integral hu hb).symm
  have hf : Measurable f := by unfold f; fun_prop
  refine profile (spectrum_moment hu).1 (spectrum_pos u) (h _ hf) (h _ (hf.pow_const 2))
    ?_ ?_ hγ hn
  · rw [hG,h weight (by unfold weight high; fun_prop)]
  rw [hL,h high (by unfold high; fun_prop),spectrum_mass hu,(spectrum_moment hu).2]

end DrumProof.Grid.Frequency
