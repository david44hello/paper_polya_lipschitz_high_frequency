-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.VolumePrice
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal symmDiff

set_option autoImplicit false

variable {d : ℕ} {U : Set (E d)} {e : E d} {ℓ Q : ℝ}

/-- The discrepancy between two sections is jointly measurable in their heights. -/
theorem section_symmDiff_measurable (hU : IsOpen U) (f : Frame e) :
    Measurable (fun p : ℝ × ℝ => vol (sectionAt U f p.2 ∆ sectionAt U f p.1)) := by
  have hm := hU.measurableSet.preimage f.continuous_point.measurable
  have hy := hm.preimage (show Measurable (fun p : (ℝ × ℝ) × E (d-1) => (p.1.2,p.2))
    by fun_prop)
  have hx := hm.preimage (show Measurable (fun p : (ℝ × ℝ) × E (d-1) => (p.1.1,p.2))
    by fun_prop)
  exact (measurable_measure_prodMk_left (ν := volume) (hy.symmDiff hx)).ennreal_toReal

/-- Each anchor, including a height with empty section, gives an integrable
discrepancy on every bounded interval. -/
theorem section_symmDiff_integrableOn (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (he : ‖e‖ = 1) (f : Frame e) (x a b : ℝ) :
    IntegrableOn (fun y => vol (sectionAt U f y ∆ sectionAt U f x)) (Ioo a b) := by
  obtain ⟨R,hR⟩ := hb.subset_ball 0
  have hs := sectionAt_subset_ball he f hR
  have hm := (section_symmDiff_measurable hU f).comp (measurable_prodMk_left (x := x))
  refine IntegrableOn.of_bound (by simp) hm.aestronglyMeasurable
    (vol (ball (0 : E (d-1)) R)) ?_
  filter_upwards with y
  rw [Real.norm_of_nonneg (vol_nonneg _)]
  exact measureReal_mono (symmDiff_subset_union.trans (union_subset (hs y) (hs x)))
    measure_ball_lt_top.ne

/-- At a fixed displacement the total section discrepancy is exactly the
volume changed by translating the whole set along the frame axis. -/
theorem section_symmDiff_shift (hU : IsOpen U) (hv : volume U ≠ ⊤)
    (he : ‖e‖ = 1) (f : Frame e) (t : ℝ) :
    Integrable (fun x => vol (sectionAt U f (x-t) ∆ sectionAt U f x)) ∧
      (∫ x, vol (sectionAt U f (x-t) ∆ sectionAt U f x)) = change U (t • e) := by
  let A := f.point ⁻¹' (U ∆ shift U (t • e))
  have ht : MeasurableSet (shift U (t • e)) := by
    rw [shift_preimage]
    exact hU.measurableSet.preimage (measurable_id.add measurable_const)
  have hm := hU.measurableSet.symmDiff ht
  have ha : MeasurableSet A := hm.preimage f.continuous_point.measurable
  have hvol : (volume.prod volume) A = volume (U ∆ shift U (t • e)) :=
    (f.measure_preserving he).measure_preimage hm.nullMeasurableSet
  have hf := hvol.trans_ne (measure_ne_top_of_subset symmDiff_subset_union
    (measure_union_ne_top hv (shift_finite hv _)))
  have hslice (x : ℝ) : sectionAt U f (x-t) ∆ sectionAt U f x = Prod.mk x ⁻¹' A := by
    rw [symmDiff_comm]
    ext y
    simp only [A,sectionAt,mem_symmDiff,mem_preimage,mem_ofPred_eq,f.translate]
  simp_rw [hslice]
  refine ⟨Measure.integrable_measure_prodMk_left ha hf,?_⟩
  exact (integral_toReal (measurable_measure_prodMk_left ha).aemeasurable
    (Measure.ae_measure_lt_top ha hf)).trans
      (congrArg ENNReal.toReal ((Measure.prod_apply ha).symm.trans hvol))

private theorem axial_change_integrableOn (hU : IsOpen U) (hv : volume U ≠ ⊤)
    (e : E d) (ℓ : ℝ) :
    IntegrableOn (fun t : ℝ => change U (t • e)) (Ioo (-ℓ) ℓ) := by
  have hc : Continuous (fun t : ℝ => change U (t • e)) :=
    (change_continuous hU hv).comp (continuous_id.smul continuous_const)
  exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self

/-- Integrating over the anchor and its window is equivalent to integrating
the translation discrepancy over the allowed displacements. -/
theorem boundary_oscillation_integral (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (he : ‖e‖ = 1) (f : Frame e) (hℓ : 0 < ℓ) :
    Measurable (fun x => ∫ y in Ioo (x-ℓ) (x+ℓ), vol (sectionAt U f y ∆ sectionAt U f x)) ∧
    Integrable (fun x => ∫ y in Ioo (x-ℓ) (x+ℓ), vol (sectionAt U f y ∆ sectionAt U f x)) ∧
      (∫ x, ∫ y in Ioo (x-ℓ) (x+ℓ), vol (sectionAt U f y ∆ sectionAt U f x)) =
        ∫ t in Ioo (-ℓ) ℓ, change U (t • e) := by
  let D := fun p : ℝ × ℝ => vol (sectionAt U f (p.2-p.1) ∆ sectionAt U f p.2)
  have hp : Measurable (fun p : ℝ × ℝ => (p.2,p.2-p.1)) := by fun_prop
  have hm : Measurable D := by
    have h := (section_symmDiff_measurable hU f).comp hp
    exact h
  have hs := section_symmDiff_shift hU hb.measure_lt_top.ne he f
  have hi : Integrable D ((volume.restrict (Ioo (-ℓ) ℓ)).prod volume) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
      ⟨Eventually.of_forall fun t => (hs t).1,?_⟩
    have hn (t x : ℝ) : ‖D (t,x)‖ = D (t,x) := Real.norm_of_nonneg (vol_nonneg _)
    simp_rw [hn]
    exact (axial_change_integrableOn hU hb.measure_lt_top.ne e ℓ).congr_fun_ae
      (Eventually.of_forall fun t => (hs t).2.symm)
  have hw (x : ℝ) : (∫ y in Ioo (x-ℓ) (x+ℓ), vol (sectionAt U f y ∆ sectionAt U f x)) =
      ∫ t in Ioo (-ℓ) ℓ, D (t,x) := by
    have h := intervalIntegral.integral_comp_sub_left (a := -ℓ) (b := ℓ)
      (fun y => vol (sectionAt U f y ∆ sectionAt U f x)) x
    rw [sub_neg_eq_add,intervalIntegral.integral_of_le (by linarith : -ℓ ≤ ℓ),
      intervalIntegral.integral_of_le (by linarith : x-ℓ ≤ x+ℓ),
      integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo] at h
    exact h.symm
  simp_rw [hw]
  refine ⟨hm.stronglyMeasurable.integral_prod_left'.measurable,hi.integral_prod_right,?_⟩
  rw [← integral_prod_symm D hi,integral_prod D hi]
  exact integral_congr_ae (Eventually.of_forall fun t => (hs t).2)

/-- Local oscillation bound for averaging the choice of anchor height. -/
theorem boundary_oscillation (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (he : ‖e‖ = 1) (f : Frame e) (hℓ : 0 < ℓ) (hQ : 0 ≤ Q)
    (h : ∀ t : ℝ, |t| ≤ ℓ → change U (t • e) ≤ Q) :
    Integrable (fun x => ∫ y in Ioo (x-ℓ) (x+ℓ), vol (sectionAt U f y ∆ sectionAt U f x)) ∧
      (∫ x, ∫ y in Ioo (x-ℓ) (x+ℓ), vol (sectionAt U f y ∆ sectionAt U f x)) ≤ 2*ℓ*Q := by
  obtain ⟨_,hi,heq⟩ := boundary_oscillation_integral hU hb he f hℓ
  refine ⟨hi,heq.trans_le ?_⟩
  calc
    _ ≤ ∫ _ in Ioo (-ℓ) ℓ, Q :=
      setIntegral_mono_on (axial_change_integrableOn hU hb.measure_lt_top.ne e ℓ)
        (integrableOn_const (by simp)) measurableSet_Ioo
        (fun t ht => h t (abs_le.mpr ⟨ht.1.le,ht.2.le⟩))
    _ ≤ 2*ℓ*Q := by
      rw [setIntegral_const,smul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ hQ
      rw [volume_real_Ioo_of_le (by linarith),sub_neg_eq_add,two_mul]

end DrumProof.Grid.Frequency
