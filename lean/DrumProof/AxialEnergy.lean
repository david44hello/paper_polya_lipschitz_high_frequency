-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.AxialBands
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

variable {d : ℕ} {e : E d} {S : Set (E d)} {u : E d → ℝ} {J : ℝ}

def transverseExcess (e : E d) (u : E d → ℝ) :=
  ∫ ξ, max (transverseSq e ξ - 1) 0 * ‖amplitude u ξ‖^2

def axialKinetic (e : E d) (J : ℝ) (u : E d → ℝ) :=
  ∫ ξ in ringCylinder e J, ⟪ξ,e⟫_ℝ^2 * ‖amplitude u ξ‖^2

def beyondExcess (e : E d) (J : ℝ) (u : E d → ℝ) :=
  ∫ ξ in beyondCylinder e J, (transverseSq e ξ - 1) * ‖amplitude u ξ‖^2

theorem bulk_integrable (hu : u ∈ testFunctions S) :
    Integrable (fun ξ => (‖ξ‖^2 - 1) * ‖amplitude u ξ‖^2) := by
  simp_rw [sub_mul,one_mul]
  exact (amplitude_energy hu).1.sub (amplitude_mass hu).1.norm.integrable_sq

theorem axial_integrable (he : ‖e‖ = 1) (hu : u ∈ testFunctions S) :
    Integrable (fun ξ => ⟪ξ,e⟫_ℝ^2 * ‖amplitude u ξ‖^2) := by
  have hc := amplitude_continuous hu
  apply (amplitude_energy hu).1.mono_nonneg
    (by exact Continuous.aestronglyMeasurable (by fun_prop :
      Continuous fun ξ => ⟪ξ,e⟫_ℝ^2 * ‖amplitude u ξ‖^2))
    (Eventually.of_forall fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  filter_upwards with ξ
  have h := abs_real_inner_le_norm ξ e
  rw [he,mul_one] at h
  have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hs
  exact mul_le_mul_of_nonneg_right hs (sq_nonneg _)

theorem excess_integrable (he : ‖e‖ = 1) (hu : u ∈ testFunctions S) :
    Integrable (fun ξ => (transverseSq e ξ - 1) * ‖amplitude u ξ‖^2) := by
  have h := (bulk_integrable hu).sub (axial_integrable he hu)
  apply h.congr
  filter_upwards with ξ
  simp only [Pi.sub_apply]
  unfold transverseSq
  ring

/-- The axial derivative is used on the finite ring alone. Beyond the
cutoff the cost uses only transverse excess energy. -/
theorem axial_energy_split (he : ‖e‖ = 1) (hu : u ∈ testFunctions S) (hj : 1 ≤ J) :
    (∫ ξ in ringCylinder e J, (‖ξ‖^2 - 1) * ‖amplitude u ξ‖^2) + beyondExcess e J u =
      axialKinetic e J u + transverseExcess e u := by
  let A := ringCylinder e J
  let B := beyondCylinder e J
  have ha : MeasurableSet A := ring_meas e J
  have hb : MeasurableSet B := beyond_meas e J
  have heq : (fun ξ => max (transverseSq e ξ - 1) 0 * ‖amplitude u ξ‖^2) =
      (A ∪ B).indicator (fun ξ => (transverseSq e ξ - 1) * ‖amplitude u ξ‖^2) := by
    funext ξ
    have hm : ξ ∈ A ∪ B ↔ 1 < transverseSq e ξ := by
      change (1 < transverseSq e ξ ∧ transverseSq e ξ ≤ J^2 ∨ J^2 < transverseSq e ξ) ↔ _
      have : 1 ≤ J^2 := by nlinarith
      constructor
      · rintro (⟨h,_⟩|h)
        · exact h
        exact this.trans_lt h
      intro h
      exact (le_or_gt (transverseSq e ξ) (J^2)).imp (fun h' => ⟨h,h'⟩) id
    by_cases h : 1 < transverseSq e ξ
    · rw [indicator_of_mem (hm.mpr h),max_eq_left (sub_nonneg.mpr h.le)]
    rw [indicator_of_notMem (mt hm.mp h),max_eq_right (sub_nonpos.mpr (le_of_not_gt h)),zero_mul]
  have hs : Disjoint A B := disjoint_left.mpr fun _ h h' => h.2.not_gt h'
  have hi := excess_integrable he hu
  have h₁ := axial_integrable he hu
  unfold transverseExcess axialKinetic beyondExcess
  rw [heq,integral_indicator (ha.union hb),setIntegral_union hs hb hi.integrableOn hi.integrableOn,
    ← add_assoc,← integral_add h₁.integrableOn hi.integrableOn]
  congr 1
  apply integral_congr_ae
  filter_upwards with ξ
  unfold transverseSq
  ring

end DrumProof.Grid.Frequency
