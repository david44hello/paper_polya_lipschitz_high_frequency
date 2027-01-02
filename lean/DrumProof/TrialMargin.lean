-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.BallConditions
public import DrumProof.TrialContinuity
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid
open MeasureTheory Metric

set_option autoImplicit false

/-- Strict negativity on a finite-dimensional trial space gives a uniform
quadratic margin in basis coordinates. -/
theorem trial_margin {d : ℕ} {F Z : Set (E d)} {V : Submodule ℝ (E d → ℝ)} {M : ℝ}
    (hv : Negative F Z M V) :
    ∃ (c : ℝ) (e : V ≃ₗ[ℝ] (Fin (Module.finrank ℝ V) → ℝ)), 0 < c ∧
      ∀ v : V, energy v.val - mass v.val - M * (∫ y in Z ∩ F, v.val y ^ 2) ≤ -c * ‖e v‖^2 := by
  obtain ⟨hf, hV, hneg⟩ := hv
  let b := (Module.finBasis ℝ V).equivFun.symm
  let L := V.subtype.comp b.toLinearMap
  have hL (a) : L a ∈ testFunctions F := hV (b a).2
  let q := fun a => energy (L a) - mass (L a) - M * (∫ y in Z ∩ F, L a y ^ 2)
  have hq : Continuous q := by
    have hi := integral_sq_continuous volume L (fun a => test_memLp (hL a))
    have hj := integral_sq_continuous (volume.restrict (Z ∩ F)) L
      (fun a => (test_memLp (hL a)).restrict (Z ∩ F))
    exact ((energy_continuous L hL).sub hi).sub (continuous_const.mul hj)
  have hscale (r : ℝ) (a) : q (r • a) = r ^ 2 * q a := by
    unfold q
    rw [map_smul, energy_mul (hL a)]
    simp only [mass, Pi.smul_apply, smul_eq_mul, mul_pow, integral_const_mul]
    ring
  let S := sphere (0 : Fin (Module.finrank ℝ V) → ℝ) 1
  have hs : ∃ c : ℝ, 0 < c ∧ ∀ a ∈ S, q a ≤ -c := by
    by_cases hn : S.Nonempty
    · obtain ⟨a, ha, hmax⟩ := (isCompact_sphere _ _).exists_isMaxOn hn hq.continuousOn
      have hne : L a ≠ 0 := by
        intro hz
        have h₀ : b a = b 0 := by rw [map_zero]; exact Subtype.ext hz
        simp [b.injective h₀] at ha
      refine ⟨-q a, neg_pos.mpr ?_, ?_⟩
      · unfold q
        rw [sub_sub]
        exact sub_neg.mpr (hneg _ (b a).2 hne)
      · rw [neg_neg]
        exact fun _ hw => hmax hw
    · exact ⟨1, one_pos, fun a ha => (hn ⟨a, ha⟩).elim⟩
  obtain ⟨c, hc, hbound⟩ := hs
  refine ⟨c, b.symm, hc, ?_⟩
  intro v
  obtain ⟨a, rfl⟩ := b.surjective v
  rw [b.symm_apply_apply]
  change q a ≤ -c * ‖a‖ ^ 2
  by_cases ha : a = 0
  · subst a
    simpa using (hscale 0 0).le
  have hp := norm_pos_iff.mpr ha
  have hu : ‖a‖⁻¹ • a ∈ S := by
    unfold S
    rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hp).le]
    exact inv_mul_cancel₀ hp.ne'
  have h := mul_le_mul_of_nonneg_left (hbound _ hu) (sq_nonneg ‖a‖)
  rwa [← hscale, smul_inv_smul₀ hp.ne', mul_comm _ (-c)] at h

end DrumProof.Grid
