-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.BoundaryAverage
public import DrumProof.SliceVolume
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency.Rough
open Set MeasureTheory Real Filter
open scoped ENNReal symmDiff

set_option autoImplicit false

variable {d : ℕ} {U : Set (E d)} {e : E d} {ℓ Q : ℝ}

/-- Almost every height has a section of finite volume. -/
theorem ae_finite (hU : Drum U) (he : ‖e‖ = 1) (f : Frame e) :
    ∀ᵐ x, volume (sectionAt U f x) ≠ ⊤ :=
  (Slice.section_volume hU he f).2.2

/-- For a finite anchor section, the sum of the two section volumes gives
an integrable bound for the discrepancy on any bounded interval. -/
theorem diff_integrable (hU : Drum U) (he : ‖e‖ = 1) (f : Frame e) (t : ℝ)
    (ht : volume (sectionAt U f t) ≠ ⊤) (a b : ℝ) :
    IntegrableOn (fun y => vol (sectionAt U f y ∆ sectionAt U f t)) (Ioo a b) := by
  have hm := (section_symmDiff_measurable hU.1 f).comp (measurable_prodMk_left (x := t))
  have hv : IntegrableOn (fun y => vol (sectionAt U f y)) (Ioo a b) :=
    (Slice.section_volume hU he f).1.integrableOn
  have hc : IntegrableOn (fun _ => vol (sectionAt U f t)) (Ioo a b) :=
    integrableOn_const (by simp)
  refine (hv.fun_add hc).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_of_ae (ae_finite hU he f)] with y hy
  rw [Real.norm_of_nonneg (vol_nonneg _)]
  exact (measureReal_mono symmDiff_subset_union (measure_union_ne_top hy ht)).trans
    (measureReal_union_le _ _)

/-- Integrate the section discrepancy first at fixed displacement to bound
the total axial window cost for a drum of finite volume. -/
theorem osc (hU : Drum U) (he : ‖e‖ = 1) (f : Frame e) (hℓ : 0 < ℓ) (hQ : 0 ≤ Q)
    (h : ∀ t : ℝ, |t| ≤ ℓ → change U (t • e) ≤ Q) :
    Integrable (axialWindow U f ℓ) ∧
      (∫ x, axialWindow U f ℓ x) ≤ 2*ℓ*Q := by
  let D := fun p : ℝ × ℝ => vol (sectionAt U f (p.2-p.1) ∆ sectionAt U f p.2)
  have hp : Measurable (fun p : ℝ × ℝ => (p.2,p.2-p.1)) := by fun_prop
  have hm : Measurable D := by
    have hcomp := (section_symmDiff_measurable hU.1 f).comp hp
    exact hcomp
  have hs := section_symmDiff_shift hU.1 hU.2.2 he f
  have hc : IntegrableOn (fun t : ℝ => change U (t • e)) (Ioo (-ℓ) ℓ) := by
    have hcont : Continuous (fun t : ℝ => change U (t • e)) :=
      (change_continuous hU.1 hU.2.2).comp (continuous_id.smul continuous_const)
    exact hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hi : Integrable D ((volume.restrict (Ioo (-ℓ) ℓ)).prod volume) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
      ⟨Eventually.of_forall fun t => (hs t).1,?_⟩
    have hn (t x : ℝ) : ‖D (t,x)‖ = D (t,x) := Real.norm_of_nonneg (vol_nonneg _)
    simp_rw [hn]
    exact hc.congr_fun_ae (Eventually.of_forall fun t => (hs t).2.symm)
  have hw : axialWindow U f ℓ = fun x => ∫ t in Ioo (-ℓ) ℓ, D (t,x) := by
    funext x
    have heq := intervalIntegral.integral_comp_sub_left (a := -ℓ) (b := ℓ)
      (fun y => vol (sectionAt U f y ∆ sectionAt U f x)) x
    rw [sub_neg_eq_add,intervalIntegral.integral_of_le (by linarith : -ℓ ≤ ℓ),
      intervalIntegral.integral_of_le (by linarith : x-ℓ ≤ x+ℓ),
      integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo] at heq
    exact heq.symm
  rw [hw]
  refine ⟨hi.integral_prod_right,?_⟩
  rw [← integral_prod_symm D hi,integral_prod D hi]
  calc
    _ = ∫ t in Ioo (-ℓ) ℓ, change U (t • e) :=
      integral_congr_ae (Eventually.of_forall fun t => (hs t).2)
    _ ≤ ∫ _ in Ioo (-ℓ) ℓ, Q :=
      setIntegral_mono_on hc (integrableOn_const (by simp)) measurableSet_Ioo
        (fun t ht => h t (abs_le.mpr ⟨ht.1.le,ht.2.le⟩))
    _ ≤ 2*ℓ*Q := by
      rw [setIntegral_const,smul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ hQ
      rw [volume_real_Ioo_of_le (by linarith),sub_neg_eq_add,two_mul]

end DrumProof.Grid.Frequency.Rough
