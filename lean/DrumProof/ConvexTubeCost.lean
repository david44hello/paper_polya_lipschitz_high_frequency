-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.SlabShape
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.LongSlab
open Set MeasureTheory Metric Filter Grid.Frequency
open scoped ENNReal

set_option autoImplicit false

variable {m : ℕ} {Z K V : Set (E m)} {r : ℝ}

/-- Dilate about a center admitting an inscribed ball of radius greater than one. -/
private theorem thickening_two_volume (hZ : Body Z) (hr : 2 ≤ inradius Z) :
    vol (thickening 2 Z) ≤ 3^m * vol Z := by
  obtain ⟨c,s,hs,hb⟩ := (hZ.inner zero_lt_one (by linarith)).2.1
  have hsub : thickening 2 Z ⊆ AffineMap.homothety c (3:ℝ) '' Z := by
    intro x hx
    obtain ⟨z,hz,hxz⟩ := mem_thickening_iff.mp hx
    have hy : (1/2:ℝ) • (x-z) + c ∈ Z := by
      apply hb
      rw [mem_ball,dist_eq_norm,add_sub_cancel_right,norm_smul,Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
      rw [dist_eq_norm] at hxz
      linarith only [hxz,hs]
    refine ⟨_,hZ.2.2.2 hz hy (by norm_num : (0:ℝ) ≤ 1/3)
      (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num),?_⟩
    rw [AffineMap.homothety_apply,vsub_eq_sub,vadd_eq_add]
    module
  have h := measure_mono (μ := volume) hsub
  rw [Measure.addHaar_image_homothety,finrank_euclideanSpace_fin,abs_of_pos (by positivity)] at h
  have hv := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hZ.drum.2.2) h
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at hv
  exact hv

private theorem thickening_two_area (hm : 2 ≤ m) (ha : InballArea m)
    (hZ : Body Z) (hr : 2 ≤ inradius Z) (hV : Body (thickening 2 Z)) :
    surface (thickening 2 Z) ≤ m * 3^m * (vol Z / inradius Z) := by
  let : NeZero m := ⟨by omega⟩
  have hrad : inradius Z ≤ inradius (thickening 2 Z) := by
    refine csSup_le_csSup ?_ ⟨0,le_rfl,0,by simp⟩ ?_
    · refine ⟨diam (thickening 2 Z),?_⟩
      rintro s ⟨hs,y,hy⟩
      have h := diam_mono hy hV.2.2.1
      rw [diam_ball_eq y hs,two_mul] at h
      exact (le_add_of_nonneg_right hs).trans h
    rintro s ⟨hs,y,hy⟩
    exact ⟨hs,y,hy.trans (self_subset_thickening (by norm_num) _)⟩
  rw [← mul_div_assoc,le_div_iff₀ (by linarith : 0 < inradius Z),mul_comm,mul_assoc]
  exact (mul_le_mul_of_nonneg_right hrad (surface_nonneg _)).trans
    ((ha _ hV).trans (mul_le_mul_of_nonneg_left (thickening_two_volume hZ hr) (by positivity)))

/-- Empty inner layers have zero surface area. Every nonempty layer is a body
by boundedness of the enclosing set. -/
private theorem parallel_integral_le (hmono : SurfaceMono m) (hV : Body V)
    (hr : 0 < r) (F : ℝ → Set (E m))
    (hF : ∀ t ∈ Ioo (0:ℝ) r, IsOpen (F t) ∧ Convex ℝ (F t) ∧ F t ⊆ V) :
    (∫ t in Ioo (0:ℝ) r, surface (F t)) ≤ r * surface V := by
  calc
    _ ≤ ∫ _t in Ioo (0:ℝ) r, surface V := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun t => surface_nonneg _)
        (integrableOn_const (s := Ioo 0 r) (by simp)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      obtain ⟨ho,hc,hs⟩ := hF t ht
      rcases (F t).eq_empty_or_nonempty with he | hn
      · rw [he,show surface (∅ : Set (E m)) = 0 by simp [surface]]
        exact surface_nonneg _
      exact hmono _ _ ⟨ho,hn,hV.2.2.1.subset hs,hc⟩ hV hs
    _ = _ := by simp [hr.le,smul_eq_mul]

private theorem parallel_bounds (hmono : SurfaceMono m) (hco : ParallelCoarea m)
    (hV : Body V) (ho : IsOpen K) (hc : Convex ℝ K) (hr : 0 < r)
    (hs : thickening r K ⊆ V) :
    vol (thickening r K) - vol K ≤ r * surface V ∧
    vol K - vol (innerLayer K r) ≤ r * surface V := by
  have hKV := (self_subset_thickening hr K).trans hs
  rcases K.eq_empty_or_nonempty with rfl | hn
  · have he : innerLayer (∅ : Set (E m)) r = ∅ := subset_empty_iff.mp (innerLayer_subset hr.le)
    rw [thickening_empty,he,sub_self]
    exact ⟨mul_nonneg hr.le (surface_nonneg _),mul_nonneg hr.le (surface_nonneg _)⟩
  have hK : Body K := ⟨ho,hn,hV.2.2.1.subset hKV,hc⟩
  obtain ⟨hout,hin⟩ := hco K hK r hr
  rw [hout,hin]
  constructor
  · exact parallel_integral_le hmono hV hr (fun t => thickening t K) fun t ht =>
      ⟨isOpen_thickening,hc.thickening t,(thickening_mono ht.2.le _).trans hs⟩
  exact parallel_integral_le hmono hV hr (innerLayer K) fun t ht =>
    ⟨innerLayer_open _ _,innerLayer_convex hc _,(innerLayer_subset ht.1.le).trans hKV⟩

private theorem tube_layer_le (ho : IsOpen K) (hb : Bornology.IsBounded K) (hr : 0 < r) :
    vol (tube K r) ≤ vol (thickening r K) - vol (innerLayer K r) := by
  have hs : tube K r ⊆ thickening r K \ innerLayer K r := by
    rw [tube,← thickening_eq_biUnion_ball]
    have h := thickening_subset_of_subset r (frontier_subset_closure (s := K))
    rw [thickening_closure] at h
    intro x hx
    refine ⟨h hx,?_⟩
    obtain ⟨y,hy,hxy⟩ := mem_thickening_iff.mp hx
    rintro ⟨s,hrs,hb'⟩
    apply hy.2
    rw [ho.interior_eq]
    exact hb' (mem_ball_comm.mp (mem_ball.mpr (hxy.trans hrs)))
  have hf : volume (thickening r K) ≠ ⊤ := hb.thickening.measure_lt_top.ne
  apply (measureReal_mono hs (measure_ne_top_of_subset sdiff_subset hf)).trans
  exact (measureReal_sdiff ((innerLayer_subset hr.le).trans (self_subset_thickening hr K))
    (innerLayer_open K r).measurableSet hf).le

/-- The constant `4 * m * 3^m` controls the two-sided tube and every thin
outer layer, even when the convex subset is empty or has small inradius. -/
theorem convex_tube_cost (hm : 2 ≤ m) (hmono : SurfaceMono m) (hco : ParallelCoarea m)
    (ha : InballArea m) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Z K : Set (E m)}, Body Z → 2 ≤ inradius Z →
      K ⊆ Z → IsOpen K → Convex ℝ K →
      vol (tube K 2) ≤ C * (vol Z / inradius Z) ∧
      ∀ η : ℝ, 0 < η → η ≤ 1 →
        vol (thickening η K \ K) ≤ C * η * (vol Z / inradius Z) := by
  refine ⟨4*m*3^m,by positivity,?_⟩
  intro Z K hZ hr hs ho hc
  have h₂ : (0:ℝ) < 2 := by norm_num
  have hV : Body (thickening 2 Z) :=
    ⟨isOpen_thickening,hZ.2.1.mono (self_subset_thickening h₂ _),
      hZ.2.2.1.thickening,hZ.2.2.2.thickening 2⟩
  have hb := hZ.2.2.1.subset hs
  have hsub := thickening_subset_of_subset 2 hs
  have harea := thickening_two_area hm ha hZ hr hV
  constructor
  · obtain ⟨hout,hin⟩ := parallel_bounds hmono hco hV ho hc h₂ hsub
    apply (tube_layer_le ho hb h₂).trans
    linarith only [hout,hin,harea]
  intro η hη hη'
  have hv : vol (thickening η K \ K) = vol (thickening η K) - vol K :=
    measureReal_sdiff (self_subset_thickening hη K) ho.measurableSet hb.thickening.measure_lt_top.ne
  rw [hv]
  apply (parallel_bounds hmono hco hV ho hc hη
    ((thickening_mono (by linarith : η ≤ 2) _).trans hsub)).1.trans
  linarith only [mul_le_mul_of_nonneg_left harea hη.le,
    mul_nonneg hη.le (surface_nonneg (thickening 2 Z))]

end DrumProof.LongSlab
