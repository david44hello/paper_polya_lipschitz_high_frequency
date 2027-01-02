-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.AxialBands
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter
open scoped InnerProductSpace

set_option autoImplicit false

variable {d : ℕ} {e : E d} {S : Set (E d)} {u : E d → ℝ} {J : ℝ}

theorem split_cylinder (e : E d) (hJ : 1 ≤ J) (hu : u ∈ testFunctions S) (y : E d) :
    portion (belowCylinder e) u y + portion (ringCylinder e J) u y +
      portion (beyondCylinder e J) u y = u y := by
  have hcut : 1 ≤ J^2 := one_le_pow₀ hJ
  have hsplit : (belowCylinder e).indicator (amplitude u) +
      (ringCylinder e J).indicator (amplitude u) +
      (beyondCylinder e J).indicator (amplitude u) = amplitude u := by
    funext ξ
    simp only [Pi.add_apply,Set.indicator,belowCylinder,ringCylinder,beyondCylinder,mem_ofPred_eq]
    rcases le_or_gt (transverseSq e ξ) 1 with h|h
    · simp [h,not_lt.mpr h,not_lt.mpr (h.trans hcut)]
    rcases le_or_gt (transverseSq e ξ) (J^2) with h'|h'
    · simp [h,not_le.mpr h,h',not_lt.mpr h']
    · simp [not_le.mpr h,h',not_le.mpr h']
  have hi := amplitude_integrable hu
  have he := congrArg inverse hsplit
  rw [inverse_add ((hi.indicator (below_meas e)).add (hi.indicator (ring_meas e J)))
    (hi.indicator (beyond_meas e J)),
    inverse_add (hi.indicator (below_meas e)) (hi.indicator (ring_meas e J))] at he
  exact (congrFun he y).trans (reconstruct hu y)

/-- Only transverse kinetic energy is charged on the outer cylinder. -/
theorem cylinder_tail (e : E d) (hJ : 1 ≤ J) (hu : u ∈ testFunctions S)
    {σ : Measure (E d)} (hs : σ ≤ volume) :
    (J^2 - 1) * (∫ y, (portion (beyondCylinder e J) u y)^2 ∂σ) ≤
      ∫ ξ in beyondCylinder e J, (transverseSq e ξ - 1) * ‖amplitude u ξ‖^2 := by
  have hcut : 1 ≤ J^2 := one_le_pow₀ hJ
  have hm := beyond_meas e J
  obtain ⟨hi,hp⟩ := portion_energy hu hm
  have hσ := integral_mono_measure hs (Eventually.of_forall fun _ => sq_nonneg _) hi
  refine (mul_le_mul_of_nonneg_left (hσ.trans hp) (sub_nonneg.mpr hcut)).trans ?_
  have ht : IntegrableOn (fun ξ => (transverseSq e ξ - 1) * ‖amplitude u ξ‖^2)
      (beyondCylinder e J) := by
    have hc : Continuous (fun ξ => (transverseSq e ξ - 1) * ‖amplitude u ξ‖^2) :=
      ((transverseSq_continuous e).sub continuous_const).mul ((amplitude_continuous hu).norm.pow 2)
    refine (amplitude_energy hu).1.integrableOn.mono_nonneg hc.aestronglyMeasurable ?_ ?_
    · filter_upwards [ae_restrict_mem hm] with ξ hξ
      have h : J^2 < transverseSq e ξ := hξ
      exact mul_nonneg (sub_nonneg.mpr (hcut.trans h.le)) (sq_nonneg _)
    · exact Eventually.of_forall fun ξ => mul_le_mul_of_nonneg_right
        ((sub_le_self _ zero_le_one).trans (sub_le_self _ (sq_nonneg ⟪ξ,e⟫_ℝ))) (sq_nonneg _)
  rw [← integral_const_mul]
  have hmass := (amplitude_mass hu).1.norm.integrable_sq
  apply setIntegral_mono_on (hmass.const_mul (J^2 - 1)).integrableOn ht hm
  intro ξ hξ
  have h : J^2 < transverseSq e ξ := hξ
  exact mul_le_mul_of_nonneg_right (sub_le_sub_right h.le 1) (sq_nonneg _)

end DrumProof.Grid.Frequency
