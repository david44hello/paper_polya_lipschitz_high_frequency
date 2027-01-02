-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.AxialDerivative
public import DrumProof.SectionRegular
public import DrumProof.LinePlancherel
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

variable {d : ℕ} {S : Set (E d)} {u : E d → ℝ} {e : E d}

theorem fiber_mass (hd : 1 ≤ d) (f : Frame e) (he : ‖e‖ = 1)
    (hu : u ∈ testFunctions S) (ξ : E (d-1)) :
    (∫ t, ‖amplitude (sectionFn f u t) ξ‖^2) =
      ∫ s : ℝ, ‖axialWave f u (ξ,s)‖^2 := by
  simp_rw [axial_wave_fourier hd f he hu ξ]
  exact (line_plancherel (axial_slice_regular f he hu ξ).2 (axial_section_mem f he hu ξ)).symm

/-- Integrate any nonnegative transverse multiplier in the physical
height. The transform in that variable acts on the scalar line. -/
theorem fiber_integral (hd : 1 ≤ d) (f : Frame e) (he : ‖e‖ = 1)
    (hu : u ∈ testFunctions S) (b : ℝ → ℝ) (hb : Measurable b)
    (hp : ∀ r, 0 ≤ b r)
    (hi : Integrable (fun ξ => b (transverseSq e ξ) * ‖amplitude u ξ‖^2)) :
    Integrable (fun t => multiplier b (sectionFn f u t)) ∧
    (∫ t, multiplier b (sectionFn f u t)) =
      ∫ ξ, b (transverseSq e ξ) * ‖amplitude u ξ‖^2 := by
  let G := fun ξ => b (transverseSq e ξ) * ‖amplitude u ξ‖^2
  let P := fun z : E (d-1) × ℝ => b (‖z.1‖^2) * ‖amplitude (sectionFn f u z.2) z.1‖^2
  have heq (ξ : E (d-1)) : (∫ t : ℝ, P (ξ,t)) = ∫ s : ℝ, G (orient f (ξ,s)) := by
    unfold P G
    simp_rw [orient_transverse f he,integral_const_mul,fiber_mass hd f he hu ξ]
    rfl
  have hm : Measurable P := (hb.comp (measurable_fst.norm.pow_const 2)).mul
    ((section_amplitude_continuous f he hu).norm.pow 2).measurable
  have hG : Integrable (G ∘ orient f) (volume.prod volume) :=
    (orient_measure f he).integrable_comp_of_integrable hi
  have hP : Integrable P (volume.prod volume) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    constructor
    · exact Eventually.of_forall fun ξ =>
        (axial_section_mem f he hu ξ).norm.integrable_sq.const_mul (b (‖ξ‖^2))
    refine hG.integral_prod_left.congr ?_
    filter_upwards with ξ
    refine (heq ξ).symm.trans ?_
    apply integral_congr_ae
    filter_upwards with t
    exact (Real.norm_of_nonneg (mul_nonneg (hp _) (sq_nonneg _))).symm
  refine ⟨hP.integral_prod_right,?_⟩
  change (∫ t : ℝ, ∫ ξ : E (d-1), P (ξ,t)) = ∫ ξ, G ξ
  rw [← integral_prod_symm P hP, integral_prod P hP]
  simp_rw [heq]
  exact (integral_prod (G ∘ orient f) hG).symm.trans
    ((orient_measure f he).integral_comp (orient_embed f he) G)

theorem section_excess (hd : 1 ≤ d) (f : Frame e) (he : ‖e‖ = 1)
    (hu : u ∈ testFunctions S) :
    Integrable (fun t => multiplier high (sectionFn f u t)) ∧
    (∫ t, multiplier high (sectionFn f u t)) = transverseExcess e u := by
  have hh : Measurable high := by unfold high; fun_prop
  have hx (r : ℝ) : 0 ≤ high r := le_max_right _ _
  apply fiber_integral hd f he hu high hh hx
  apply (amplitude_energy hu).1.mono_nonneg
    (((hh.comp (transverseSq_continuous e).measurable).mul
      ((amplitude_continuous hu).norm.pow 2).measurable).aestronglyMeasurable)
    (Eventually.of_forall fun ξ => mul_nonneg (hx _) (sq_nonneg _))
  filter_upwards with ξ
  exact mul_le_mul_of_nonneg_right (max_le
    ((sub_le_self _ zero_le_one).trans (sub_le_self _ (sq_nonneg _))) (sq_nonneg _)) (sq_nonneg _)

end DrumProof.Grid.Frequency
