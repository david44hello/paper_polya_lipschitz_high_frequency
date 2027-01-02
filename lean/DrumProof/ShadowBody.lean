-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.SlabShape

@[expose] public noncomputable section
namespace DrumProof.LongSlab
open Set MeasureTheory Metric Grid

variable {d : ℕ} {U : Set (E d)} {e : E d}

theorem shadow_body (hU : Body U) (he : ‖e‖ = 1) (f : Frame e) :
    Body (shadow U f) := by
  refine ⟨isOpen_iUnion (Slice.open_section hU.1 f),?_,?_,?_⟩
  · obtain ⟨p,hp⟩ := hU.2.1
    obtain ⟨⟨t,y⟩,rfl⟩ := f.point_surjective he p
    exact ⟨y,mem_iUnion.mpr ⟨t,hp⟩⟩
  · obtain ⟨R,hR⟩ := hU.2.2.1.subset_ball 0
    exact isBounded_ball.subset (iUnion_subset (Frequency.sectionAt_subset_ball he f hR))
  · intro y hy z hz a b ha hb hab
    obtain ⟨s,hs⟩ := mem_iUnion.mp hy
    obtain ⟨t,ht⟩ := mem_iUnion.mp hz
    refine mem_iUnion.mpr ⟨a*s + b*t,?_⟩
    change (a*s + b*t) • e + f.trans (a • y + b • z) ∈ U
    rw [add_smul,map_add,map_smul,map_smul,add_add_add_comm]
    simpa only [Frame.point,smul_add,smul_smul] using
      hU.2.2.2 (show f.point (s,y) ∈ U from hs) (show f.point (t,z) ∈ U from ht) ha hb hab

/-- The section through the center of an inscribed ball contains a transverse
ball of the same radius. -/
theorem inradius_shadow (hd : 2 ≤ d) (hU : Body U) (he : ‖e‖ = 1) (f : Frame e) :
    inradius U ≤ inradius (shadow U f) := by
  let : NeZero (d-1) := ⟨Nat.sub_ne_zero_of_lt hd⟩
  refine csSup_le_csSup ?_ ⟨0,le_rfl,0,by simp⟩ ?_
  · refine ⟨diam (shadow U f),?_⟩
    rintro r ⟨hr,y,hy⟩
    have h := diam_mono hy (shadow_body hU he f).2.2.1
    rw [diam_ball_eq y hr,two_mul] at h
    exact (le_add_of_nonneg_right hr).trans h
  · rintro r ⟨hr,p,hp⟩
    obtain ⟨⟨t,y⟩,rfl⟩ := f.point_surjective he p
    refine ⟨hr,y,fun z hz => mem_iUnion.mpr ⟨t,?_⟩⟩
    change f.point (t,z) ∈ U
    apply hp
    simpa only [mem_ball,Frame.point,dist_add_left,f.trans.isometry.dist_eq] using hz

theorem area_lower (h : ProjectionFormulas d) (hU : Body U) (he : ‖e‖ = 1) (f : Frame e) :
    surface U - 2 * vol (shadow U f) ≤ ∫ x, surface (sectionAt U f x) := by
  obtain ⟨_,μ,a,hμ,ha,ha₁,hm,hp,hs⟩ := h U hU e he f
  have h₁ : Integrable (fun _ => (1:ℝ)) μ := integrable_const _
  have hi : Integrable a μ := by
    refine h₁.mono' ha.aestronglyMeasurable (ha₁.mono fun x hx => ?_)
    simpa only [Real.norm_eq_abs] using hx
  have hj : Integrable (fun x => Real.sqrt (1 - (a x)^2)) μ := by
    refine h₁.mono' (measurable_const.sub (ha.pow_const 2)).sqrt.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_one.mpr (sub_le_self _ (sq_nonneg _))
  have hone : (∫ _x, (1:ℝ) ∂μ) = surface U := by
    rw [integral_const,smul_eq_mul,mul_one,hm]
  rw [← hone,← hp,← hs,← integral_sub h₁ hi.abs]
  refine integral_mono_ae (h₁.sub hi.abs) hj (ha₁.mono fun x hx => ?_)
  have hsq : (a x)^2 ≤ |a x| := by
    rw [← sq_abs,sq]
    exact mul_le_of_le_one_right (abs_nonneg _) hx
  exact (sub_le_sub_left hsq 1).trans (Real.le_sqrt_self_iff.mpr (sub_le_self _ (sq_nonneg _)))

end DrumProof.LongSlab
