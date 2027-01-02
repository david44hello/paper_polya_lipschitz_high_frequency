-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.BoundaryOscillation

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Filter
open scoped symmDiff

set_option autoImplicit false

/-- Sample an integrable function inside the interval, avoiding a prescribed null set. -/
theorem sample_interval_on {f : ℝ → ℝ} {a b : ℝ} (hf : IntegrableOn f (Ioc a b))
    (hab : a < b) {ok : ℝ → Prop} (hok : ∀ᵐ t, ok t) :
    ∃ t ∈ Ioo a b, ok t ∧ (b-a)*f t ≤ ∫ x in Ioc a b, f x := by
  obtain ⟨t,ht,ho,hs⟩ := sample_interval (hf.integrable_indicator measurableSet_Ioc) hab hok
  rw [intervalIntegral.integral_of_le hab.le,indicator_of_mem (Ioo_subset_Ioc_self ht),
    setIntegral_indicator measurableSet_Ioc,inter_self] at hs
  exact ⟨t,ht,ho,hs⟩

variable {d : ℕ}

/-- Choose an interior anchor by averaging the window discrepancy minus the
section credit. Its window contains the entire slab. -/
theorem boundary_anchor {F : Set (E d)} {e : E d} (f : Frame e) (ho : IsOpen F)
    (hb : Bornology.IsBounded F) (he : ‖e‖ = 1) {a b ℓ A B : ℝ}
    (hab : a < b) (hℓ : b-a ≤ ℓ) (hB : 0 ≤ B) {ok : ℝ → Prop} (hok : ∀ᵐ t, ok t) :
    ∃ t ∈ Ioo a b, ok t ∧
      B * (∫ y in Ioc a b, vol (sectionAt F f y ∆ sectionAt F f t)) -
        (b-a)*A*vol (sectionAt F f t) ≤
      ∫ x in Ioc a b, B/(b-a) * (∫ y in Ioo (x-ℓ) (x+ℓ),
        vol (sectionAt F f y ∆ sectionAt F f x)) - A * vol (sectionAt F f x) := by
  have hp := sub_pos.mpr hab
  have hw := (boundary_oscillation_integral ho hb he f (hp.trans_le hℓ)).2.1
  have hv : Integrable (fun x => vol (sectionAt F f x)) := by
    have hm := ho.measurableSet.preimage f.continuous_point.measurable
    have hf := (f.measure_preserving he).measure_preimage ho.measurableSet.nullMeasurableSet
    exact Measure.integrable_measure_prodMk_left hm (hf.trans_ne hb.measure_lt_top.ne)
  have hi : IntegrableOn (fun x => B/(b-a) * (∫ y in Ioo (x-ℓ) (x+ℓ),
      vol (sectionAt F f y ∆ sectionAt F f x)) - A * vol (sectionAt F f x)) (Ioc a b) :=
    ((hw.const_mul _).sub (hv.const_mul A)).integrableOn
  obtain ⟨t,ht,hgood,hs⟩ := sample_interval_on hi hab hok
  have hsub : Ioc a b ⊆ Ioo (t-ℓ) (t+ℓ) := by
    rintro y ⟨hy,hy'⟩
    exact ⟨by linarith [ht.2],by linarith [ht.1]⟩
  rw [mul_sub,← mul_assoc,mul_div_cancel₀ _ hp.ne',← mul_assoc] at hs
  refine ⟨t,ht,hgood,le_trans ?_ hs⟩
  exact sub_le_sub (mul_le_mul_of_nonneg_left
    (setIntegral_mono_set (section_symmDiff_integrableOn ho hb he f t _ _)
      (Eventually.of_forall fun _ => vol_nonneg _) (Eventually.of_forall hsub)) hB) le_rfl

end DrumProof.Grid.Frequency
