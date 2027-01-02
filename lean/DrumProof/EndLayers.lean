-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.SlabShape

@[expose] public noncomputable section
namespace DrumProof.LongSlab
open Set Metric Grid

variable {d : ℕ} {U : Set (E d)} {e : E d}

private theorem section_mix (hU : Body U) (f : Frame e) {c t a b : ℝ} {w y : E (d-1)}
    (hw : w ∈ sectionAt U f c) (hy : y ∈ sectionAt U f t)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) :
    a • w + b • y ∈ sectionAt U f (a*c + b*t) := by
  change (a*c + b*t) • e + f.trans (a • w + b • y) ∈ U
  rw [add_smul,map_add,map_smul,map_smul,add_add_add_comm]
  simpa only [Frame.point,smul_add,smul_smul] using
    hU.2.2.2 (show f.point (c,w) ∈ U from hw) (show f.point (t,y) ∈ U from hy) ha hb hab

private theorem height_dist_le (hU : Body U) (he : ‖e‖ = 1) (f : Frame e) :
    ∀ x ∈ heights U f, ∀ y ∈ heights U f, dist x y ≤ diam U := by
  rintro x ⟨v,hv⟩ y ⟨w,hw⟩
  have h := (WithLp.dist_fst_le (WithLp.toLp 2 (x,v)) (WithLp.toLp 2 (y,w))).trans_eq
    ((f.join he).isometry.dist_eq (WithLp.toLp 2 (x,v)) (WithLp.toLp 2 (y,w))).symm
  exact h.trans (dist_le_diam_of_mem hU.2.2.1 hv hw)

/-- The occupied heights form an open interval no longer than the diameter. -/
theorem heights_shape (_hd : 2 ≤ d) (hU : Body U) (he : ‖e‖ = 1) (f : Frame e) :
    ∃ l u : ℝ, l < u ∧ u-l ≤ diam U ∧ heights U f = Ioo l u := by
  obtain ⟨p,hp⟩ := hU.2.1
  obtain ⟨⟨t,y⟩,rfl⟩ := f.point_surjective he p
  have ht : t ∈ heights U f := ⟨y,hp⟩
  have ho : IsOpen (heights U f) := by
    have hproj : heights U f = Prod.fst '' (f.point ⁻¹' U) := by
      ext x
      constructor
      · rintro ⟨v,hv⟩
        exact ⟨(x,v),hv,rfl⟩
      · rintro ⟨⟨s,v⟩,hv,rfl⟩
        exact ⟨v,hv⟩
    rw [hproj]
    exact isOpenMap_fst _ (hU.1.preimage f.continuous_point)
  have hc : Convex ℝ (heights U f) := by
    rintro c ⟨w,hw⟩ s ⟨v,hv⟩ a b ha hb hab
    exact ⟨_,section_mix hU f hw hv ha hb hab⟩
  have hb : Bornology.IsBounded (heights U f) :=
    Metric.isBounded_iff.mpr ⟨_,height_dist_le hU he f⟩
  have hI := (component_ends ho hb.bddBelow hb.bddAbove ht).1
  rw [hc.isPreconnected.connectedComponentIn ht] at hI
  have hlt := nonempty_Ioo.mp (hI ▸ (show (heights U f).Nonempty from ⟨t,ht⟩))
  refine ⟨_,_,hlt,?_,hI⟩
  rw [← Real.diam_Ioo hlt.le,← hI]
  exact diam_le_of_forall_dist_le diam_nonneg (height_dist_le hU he f)

/-- Away from the two end layers the section contains a ball of radius T. -/
theorem end_clearance {z : E d} {r T l u : ℝ} (hd : 2 ≤ d) (hU : Body U)
    (he : ‖e‖ = 1) (f : Frame e) (heq : heights U f = Ioo l u)
    (hr : 0 < r) (hT : 0 < T) (hTr : T < r) (hball : ball z r ⊆ U)
    {x : ℝ} (hx : x ∈ Ioo (l+T/r*diam U) (u-T/r*diam U)) :
    T ≤ inradius (sectionAt U f x) := by
  obtain ⟨⟨c,w⟩,rfl⟩ := f.point_surjective he z
  have hw : ball w r ⊆ sectionAt U f c := by
    intro v hv
    change f.point (c,v) ∈ U
    apply hball
    simpa only [mem_ball,Frame.point,dist_add_left,f.trans.isometry.dist_eq] using hv
  have hc : c ∈ Ioo l u := by
    rw [← heq]
    exact ⟨w,hw (mem_ball_self hr)⟩
  have hwidth : u-l ≤ diam U := by
    rw [← Real.diam_Ioo (hc.1.trans hc.2).le,← heq]
    exact diam_le_of_forall_dist_le diam_nonneg (height_dist_le hU he f)
  let s := T/r
  have hs : 0 < s := div_pos hT hr
  have hs' : 0 < 1-s := sub_pos.mpr ((div_lt_one hr).mpr hTr)
  let t := (x-s*c)/(1-s)
  have ht : t ∈ heights U f := by
    rw [heq]
    unfold t
    constructor
    · rw [lt_div_iff₀' hs',lt_sub_iff_add_lt,sub_mul,one_mul,
        sub_add_eq_add_sub,add_sub_assoc,← mul_sub]
      exact lt_of_le_of_lt (add_le_add_right
        (mul_le_mul_of_nonneg_left ((sub_le_sub_right hc.2.le l).trans hwidth) hs.le) _) hx.1
    · rw [div_lt_iff₀' hs',sub_lt_iff_lt_add,sub_mul,one_mul,
        sub_add_eq_add_sub,← sub_sub_eq_add_sub,← mul_sub]
      exact hx.2.trans_le (sub_le_sub_left
        (mul_le_mul_of_nonneg_left ((sub_le_sub_left hc.1.le u).trans hwidth) hs.le) u)
  obtain ⟨y,hy⟩ := ht
  have hxt : s*c + (1-s)*t = x := by
    unfold t
    rw [mul_div_cancel₀ _ hs'.ne',add_comm,sub_add_cancel]
  let : NeZero (d-1) := ⟨Nat.sub_ne_zero_of_lt hd⟩
  refine le_csSup ?_ ⟨hT.le,s • w + (1-s) • y,?_⟩
  · obtain ⟨R,hR⟩ := hU.2.2.1.subset_ball 0
    refine ⟨diam (ball (0 : E (d-1)) R),?_⟩
    rintro a ⟨ha,v,hv⟩
    have h := diam_mono (hv.trans (Frequency.sectionAt_subset_ball he f hR x)) isBounded_ball
    rw [diam_ball_eq v ha,two_mul] at h
    exact (le_add_of_nonneg_right ha).trans h
  · intro v hv
    have hscale := smul_image_ball hs.ne' w r
    rw [Real.norm_eq_abs,abs_of_pos hs,show s*r = T from div_mul_cancel₀ _ hr.ne'] at hscale
    rw [mem_ball,← sub_add_cancel v ((1-s) • y),dist_add_right,← mem_ball,← hscale] at hv
    obtain ⟨v',hv',he'⟩ := hv
    change s • v' = v - (1-s) • y at he'
    have h := section_mix hU f (hw hv') hy hs.le hs'.le (by rw [add_comm,sub_add_cancel])
    rw [hxt,eq_sub_iff_add_eq.mp he'] at h
    exact h

end DrumProof.LongSlab
