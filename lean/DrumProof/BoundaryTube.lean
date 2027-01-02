-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.SlabShape
public import DrumProof.SliceVolume
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.LongSlab
open Set MeasureTheory Metric Filter Grid.Frequency
open scoped ENNReal

set_option autoImplicit false

variable {m : ℕ} {K V : Set (E m)} {r w : ℝ}

private theorem boundary_ball_area (hm : 1 ≤ m) (ha : InballArea m) (hr : 0 < r) :
    surface (ball (0 : E m) r) ≤ m * vol (ball (0 : E m) 1) * r^(m-1) := by
  let : NeZero m := ⟨by omega⟩
  have hB : Body (ball (0 : E m) r) :=
    ⟨isOpen_ball,nonempty_ball.mpr hr,isBounded_ball,convex_ball _ _⟩
  have hrad : r ≤ inradius (ball (0 : E m) r) := by
    refine le_csSup ⟨diam (ball (0 : E m) r),?_⟩ ⟨hr.le,0,Subset.rfl⟩
    rintro s ⟨hs,y,hy⟩
    have h := diam_mono hy hB.2.2.1
    rw [diam_ball_eq y hs,two_mul] at h
    exact (le_add_of_nonneg_right hs).trans h
  apply (mul_le_mul_iff_right₀ hr).mp
  refine (mul_le_mul_of_nonneg_right hrad (surface_nonneg _)).trans ((ha _ hB).trans_eq ?_)
  rw [Slice.ball_volume hm hr.le,mul_left_comm r,← mul_pow_sub_one (Nat.ne_of_gt hm) r,
    mul_assoc]

/-- Coarea bounds both sides of the boundary by the surface of the same
enclosing body. The inner parallel sets may be empty. -/
private theorem boundary_parallel_gap (hmono : SurfaceMono m) (hco : ParallelCoarea m)
    (hV : Body V) (ho : IsOpen K) (hc : Convex ℝ K) (hw : 0 < w)
    (hs : thickening w K ⊆ V) :
    vol (thickening w K) - vol (innerLayer K w) ≤ 2*w*surface V := by
  rcases K.eq_empty_or_nonempty with rfl | hn
  · have he : innerLayer (∅ : Set (E m)) w = ∅ := subset_empty_iff.mp (innerLayer_subset hw.le)
    rw [thickening_empty,he,sub_self]
    exact mul_nonneg (by positivity) (surface_nonneg _)
  have hKV := (self_subset_thickening hw K).trans hs
  have hK : Body K := ⟨ho,hn,hV.2.2.1.subset hKV,hc⟩
  have hint (F : ℝ → Set (E m))
      (hF : ∀ t ∈ Ioo (0:ℝ) w, IsOpen (F t) ∧ Convex ℝ (F t) ∧ F t ⊆ V) :
      (∫ t in Ioo (0:ℝ) w, surface (F t)) ≤ w * surface V := by
    calc
      _ ≤ ∫ _t in Ioo (0:ℝ) w, surface V := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun t => surface_nonneg _)
          (integrableOn_const (s := Ioo 0 w) (by simp)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        obtain ⟨hopen,hconv,hsub⟩ := hF t ht
        rcases (F t).eq_empty_or_nonempty with he | hne
        · rw [he,show surface (∅ : Set (E m)) = 0 by simp [surface]]
          exact surface_nonneg _
        exact hmono _ _ ⟨hopen,hne,hV.2.2.1.subset hsub,hconv⟩ hV hsub
      _ = _ := by simp [hw.le,smul_eq_mul]
  obtain ⟨hout,hin⟩ := hco K hK w hw
  rw [← sub_add_sub_cancel _ (vol K),hout,hin,two_mul,add_mul]
  apply add_le_add
  · exact hint (fun t => thickening t K) fun t ht =>
      ⟨isOpen_thickening,hc.thickening t,(thickening_mono ht.2.le _).trans hs⟩
  exact hint (innerLayer K) fun t ht =>
    ⟨innerLayer_open _ _,innerLayer_convex hc _,(innerLayer_subset ht.1.le).trans hKV⟩

/-- A convex open subset of a ball has a boundary tube and an inner
strip of volume at most a dimensional constant times `w * r^(m-1)`. -/
theorem boundary_tube (hm : 1 ≤ m) (hmono : SurfaceMono m) (hco : ParallelCoarea m)
    (ha : InballArea m) :
    ∃ C : ℝ, 0 < C ∧ ∀ {K : Set (E m)} {r w : ℝ}, 0 < w → w ≤ r → K ⊆ ball 0 r →
      IsOpen K → Convex ℝ K →
      vol (tube K w) ≤ C*w*r^(m-1) ∧ vol K - vol (innerLayer K (w/2)) ≤ C*w*r^(m-1) := by
  have hv := (unitBall_drum m).vol_pos
  refine ⟨2*m*vol (ball (0 : E m) 1)*2^(m-1),by positivity,?_⟩
  intro K r w hw hwr hs ho hc
  have hr := hw.trans_le hwr
  have h₂ : 0 < 2*r := by positivity
  have hV : Body (ball (0 : E m) (2*r)) :=
    ⟨isOpen_ball,nonempty_ball.mpr h₂,isBounded_ball,convex_ball _ _⟩
  have hsub : thickening w K ⊆ ball 0 (2*r) :=
    (thickening_subset_of_subset w hs).trans
      ((Metric.thickening_ball _ _ _).trans (ball_subset_ball (by linarith only [hwr])))
  have hgap := (boundary_parallel_gap hmono hco hV ho hc hw hsub).trans
    (mul_le_mul_of_nonneg_left (boundary_ball_area hm ha h₂) (by positivity))
  rw [mul_pow] at hgap
  have hb := isBounded_ball.subset hs
  have hK := self_subset_thickening hw K
  have hf : volume (thickening w K) ≠ ⊤ := hb.thickening.measure_lt_top.ne
  constructor
  · have ht : tube K w ⊆ thickening w K \ innerLayer K w := by
      rw [tube,← thickening_eq_biUnion_ball]
      have h := thickening_subset_of_subset w (frontier_subset_closure (s := K))
      rw [thickening_closure] at h
      intro x hx
      refine ⟨h hx,?_⟩
      obtain ⟨y,hy,hxy⟩ := mem_thickening_iff.mp hx
      rintro ⟨s,hws,hs'⟩
      apply hy.2
      rw [ho.interior_eq]
      exact hs' (mem_ball_comm.mp (mem_ball.mpr (hxy.trans hws)))
    apply (measureReal_mono ht (measure_ne_top_of_subset sdiff_subset hf)).trans
    rw [measureReal_sdiff ((innerLayer_subset hw.le).trans hK)
      (innerLayer_open K w).measurableSet hf]
    exact hgap.trans_eq (by ring)
  have hi : innerLayer K w ⊆ innerLayer K (w/2) := by
    rintro x ⟨s,hws,hx⟩
    exact ⟨s,(half_lt_self hw).trans hws,hx⟩
  have hf' : volume (innerLayer K (w/2)) ≠ ⊤ :=
    measure_ne_top_of_subset (innerLayer_subset (half_pos hw).le) hb.measure_lt_top.ne
  exact (sub_le_sub (measureReal_mono hK hf) (measureReal_mono hi hf')).trans
    (hgap.trans_eq (by ring))

end DrumProof.LongSlab
