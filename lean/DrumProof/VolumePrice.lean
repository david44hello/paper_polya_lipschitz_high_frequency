-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.TrialPassage
public import DrumProof.IntervalMeasure
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

set_option autoImplicit false

variable {d : ℕ} {F Z : Set (E d)} {e : E d} {l s r : ℝ}

/-- The total mass of the slab, obtained from its average transverse measure. -/
def volumePrice (Z : Set (E d)) (f : Frame e) (l s : ℝ) :=
  (s-l) * (intervalMeasure Z f l s).real univ

theorem volumePrice_self (Z : Set (E d)) (f : Frame e) (l : ℝ) :
    volumePrice Z f l l = 0 := by
  simp [volumePrice]

private theorem volumePrice_eq (Z : Set (E d)) (f : Frame e) (hls : l ≤ s) :
    volumePrice Z f l s = volume.real ((f.point ⁻¹' Z) ∩ (Ioc l s ×ˢ univ)) := by
  rcases hls.eq_or_lt with rfl | h
  · simp [volumePrice_self]
  exact interval_mass Z f h

theorem volumePrice_add (hz : BoxUnion Z) (he : ‖e‖ = 1) (f : Frame e)
    (hls : l ≤ s) (hsr : s ≤ r) :
    volumePrice Z f l r = volumePrice Z f l s + volumePrice Z f s r := by
  have hm := hz.isOpen.measurableSet.preimage f.continuous_point.measurable
  have hv := (f.measure_preserving he).measure_preimage hz.isOpen.measurableSet.nullMeasurableSet
  have hf : volume (f.point ⁻¹' Z) ≠ ⊤ := hv.trans_ne hz.isBounded.measure_lt_top.ne
  rw [volumePrice_eq Z f (hls.trans hsr), volumePrice_eq Z f hls, volumePrice_eq Z f hsr,
    ← Ioc_union_Ioc_eq_Ioc hls hsr, union_prod, inter_union_distrib_left]
  refine measureReal_union ?_ (hm.inter (measurableSet_Ioc.prod MeasurableSet.univ))
    (measure_ne_top_of_subset inter_subset_left hf) (measure_ne_top_of_subset inter_subset_left hf)
  exact disjoint_left.mpr fun _ hx hy => hx.2.1.2.not_gt hy.2.1.1

theorem volumePrice_le (hz : BoxUnion Z) (he : ‖e‖ = 1) (f : Frame e) (hls : l ≤ s) :
    volumePrice Z f l s ≤ vol Z := by
  have hv := (f.measure_preserving he).measure_preimage hz.isOpen.measurableSet.nullMeasurableSet
  have hf : volume (f.point ⁻¹' Z) ≠ ⊤ := hv.trans_ne hz.isBounded.measure_lt_top.ne
  rw [volumePrice_eq Z f hls]
  exact (measureReal_mono inter_subset_left hf).trans_eq (congrArg ENNReal.toReal hv)

variable {K : Set (E (d-1))}

theorem sectionAt_subset_ball (he : ‖e‖ = 1) (f : Frame e) {R : ℝ} (hR : F ⊆ ball 0 R)
    (t : ℝ) : sectionAt F f t ⊆ ball 0 R := by
  intro y hy
  have hx : f.point (t,y) ∈ ball 0 R := hR hy
  rw [mem_ball, dist_zero_right] at hx ⊢
  have h : ‖y‖ ≤ ‖f.point (t,y)‖ :=
    (WithLp.norm_snd_le ℝ (WithLp.toLp 2 (t,y))).trans_eq
      ((f.join he).norm_map (WithLp.toLp 2 (t,y))).symm
  exact h.trans_lt hx

theorem section_union_finite (hb : Bornology.IsBounded F) (he : ‖e‖ = 1) (f : Frame e)
    (hk : volume K ≠ ⊤) (t : ℝ) : volume (K ∪ sectionAt F f t) ≠ ⊤ := by
  obtain ⟨R,hR⟩ := hb.subset_ball 0
  exact measure_union_ne_top hk
    (measure_ne_top_of_subset (sectionAt_subset_ball he f hR t) measure_ball_lt_top.ne)

/-- Both terms are measures of sections of measurable sets in the product.
The second measure may be singular with respect to transverse volume. -/
theorem section_opening_measurable (hF : IsOpen F) (f : Frame e) (hK : IsOpen K)
    (σ : Measure (E (d-1))) [IsFiniteMeasure σ] :
    let S := fun t => K ∪ sectionAt F f t
    Measurable (fun t => vol (S t \ K) + σ.real (S t)) := by
  have hk : MeasurableSet ((Prod.snd : ℝ × E (d-1) → E (d-1)) ⁻¹' K) :=
    hK.measurableSet.preimage measurable_snd
  have hs := hk.union (hF.measurableSet.preimage f.continuous_point.measurable)
  exact (measurable_measure_prodMk_left (ν := volume) (hs.diff hk)).ennreal_toReal.add
    (measurable_measure_prodMk_left (ν := σ) hs).ennreal_toReal

/-- The opening cost on a bounded slab is integrable. A containing ball
gives a uniform bound at every height, including the endpoints. -/
theorem section_opening_integrable (hF : IsOpen F) (hb : Bornology.IsBounded F)
    (he : ‖e‖ = 1) (f : Frame e) (hK : IsOpen K)
    (σ : Measure (E (d-1))) [IsFiniteMeasure σ] (l s : ℝ) :
    let S := fun t => K ∪ sectionAt F f t
    let v := fun t => vol (S t \ K) + σ.real (S t)
    IntegrableOn v (Ioc l s) ∧
      ∀ R : ℝ, F ⊆ ball 0 R → ∀ t : ℝ, v t ≤ vol (ball (0 : E (d-1)) R) + σ.real univ := by
  intro S v
  have hbound (R : ℝ) (hR : F ⊆ ball 0 R) (t : ℝ) :
      v t ≤ vol (ball (0 : E (d-1)) R) + σ.real univ := by
    have hs : S t \ K ⊆ sectionAt F f t := fun _ hy => hy.1.resolve_left hy.2
    exact add_le_add (measureReal_mono (hs.trans (sectionAt_subset_ball he f hR t))
      measure_ball_lt_top.ne) (measureReal_mono (subset_univ _) (measure_ne_top σ _))
  refine ⟨?_,hbound⟩
  obtain ⟨R,hR⟩ := hb.subset_ball 0
  refine IntegrableOn.of_bound (by simp)
    (section_opening_measurable hF f hK σ).aestronglyMeasurable
    (vol (ball (0 : E (d-1)) R) + σ.real univ) ?_
  filter_upwards with t
  have hv : 0 ≤ v t := add_nonneg (vol_nonneg _) measureReal_nonneg
  rw [Real.norm_eq_abs, abs_of_nonneg hv]
  exact hbound R hR t

end DrumProof.Grid.Frequency
