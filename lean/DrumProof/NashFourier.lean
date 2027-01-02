-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.WallKinetic
public import DrumProof.SliceVolume
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open MeasureTheory Metric
open scoped ENNReal FourierTransform

set_option autoImplicit false

/-- Split the Fourier mass at radius R. The L¹ bound controls the ball,
and the wall kinetic energy controls its complement. -/
theorem nash_fourier {m : ℕ} {D : Set (E m)} {hD : MeasurableSet D}
    {σ : Measure (E m)} [IsFiniteMeasure σ] (hm : 1 ≤ m) (hf : volume D ≠ ⊤)
    (w : WallSpectrum hD σ) (z : w.space) {a R : ℝ} (hR : 0 < R)
    (ha : (∫ x, |(w.J z).val x|) ≤ a) :
    ‖w.J z‖^2 ≤ vol (Metric.ball (0 : E m) 1) * R^m * a^2 + (R^2)⁻¹ * ‖z‖^2 := by
  obtain ⟨hi,he⟩ := plancherel_core (f := toC (w.J z).val)
    (Complex.ofRealCLM.integrable_comp (section_integrable hD hf (w.J z)))
    (Complex.ofRealCLM.comp_memLp (w.J z).val)
  have hmass : (∫ ξ, ‖𝓕 (toC (w.J z).val) ξ‖^2) = ‖w.J z‖^2 := by
    rw [he]
    change (∫ x, ‖toC (w.J z).val x‖^2) = ‖(w.J z).val‖^2
    rw [output_sq (u := (w.J z).val) (Filter.EventuallyEq.refl _ _)]
    simp only [toC,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  let B := Metric.ball (0 : E m) R
  have hB : MeasurableSet B := measurableSet_ball
  refine ((integral_add_compl hB hi).trans hmass).symm.trans_le (add_le_add ?_ ?_)
  · have hbound (ξ : E m) : ‖𝓕 (toC (w.J z).val) ξ‖ ≤ a := by
      apply (Real.norm_fourier_le_integral_norm _ _).trans
      simp only [toC,Complex.norm_real,Real.norm_eq_abs]
      exact ha
    have hc : IntegrableOn (fun _ => a^2) B volume := integrableOn_const measure_ball_lt_top.ne
    refine (integral_mono hi.integrableOn hc fun ξ =>
      pow_le_pow_left₀ (norm_nonneg _) (hbound ξ) 2).trans_eq ?_
    rw [setIntegral_const,smul_eq_mul,← Slice.ball_volume hm hR.le]
    rfl
  obtain ⟨T⟩ := wall_trace w hf
  obtain ⟨hk,henergy⟩ := wall_fourier_energy w hf T z
  rw [le_inv_mul_iff₀ (sq_pos_of_pos hR),← integral_const_mul]
  refine le_trans ?_ (henergy.trans ((sub_le_self _ (sq_nonneg _)).trans
    (sub_le_self _ (sq_nonneg _))))
  apply le_trans _ (setIntegral_le_integral (s := Bᶜ) hk
    (Filter.Eventually.of_forall fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  apply setIntegral_mono_on (hi.const_mul (R^2)).integrableOn hk.integrableOn hB.compl
  intro ξ hξ
  have hr : R ≤ ‖ξ‖ := not_lt.mp (mt mem_ball_zero_iff.mpr hξ)
  have hπ : 1 ≤ 2 * Real.pi := by linarith only [Real.two_le_pi]
  have hkin : ‖ξ‖^2 ≤ kin ξ :=
    pow_le_pow_left₀ (norm_nonneg _) (le_mul_of_one_le_left (norm_nonneg _) hπ) 2
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ hR.le hr 2).trans hkin) (sq_nonneg _)

end DrumProof.Grid.Frequency
