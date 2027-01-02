-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.SlabShape

@[expose] public noncomputable section
namespace DrumProof.LongSlab
open Set MeasureTheory Filter Metric Grid Grid.Frequency
open scoped ENNReal

set_option autoImplicit false

variable {d : ℕ} {U : Set (E d)} {e : E d} {H t η : ℝ}

/-- A point in an interval with a missing neighbour within distance H
lies in one of the two end intervals of length H. -/
private theorem missed_length {S T : Set ℝ} (hH : 0 < H) (hc : Convex ℝ S)
    (hl : BddBelow S) (hr : BddAbove S)
    (hm : ∀ s ∈ T, s ∈ S ∧ ∃ x ∈ Icc (s-H) (s+H), x ∉ S) :
    volume T ≤ ENNReal.ofReal (2*H) := by
  have hsub : T ⊆ Icc (sInf S) (sInf S + H) ∪ Icc (sSup S - H) (sSup S) := by
    intro s hs
    obtain ⟨hs',x,⟨h₁,h₂⟩,hx⟩ := hm s hs
    have hconn : IsConnected S := ⟨⟨s,hs'⟩,hc.isPreconnected⟩
    rcases le_or_gt s (sInf S + H) with ha|ha
    · exact .inl ⟨csInf_le hl hs',ha⟩
    refine .inr ⟨le_of_not_gt fun hb => ?_,le_csSup hr hs'⟩
    exact hx (hconn.Ioo_csInf_csSup_subset hl hr
      ⟨(lt_sub_iff_add_lt.mpr ha).trans_le h₁,h₂.trans_lt (lt_sub_iff_add_lt.mp hb)⟩)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [Real.volume_Icc,Real.volume_Icc,add_sub_cancel_left,sub_sub_cancel,two_mul,
    ENNReal.ofReal_add hH.le hH.le]

/-- Integrate the two end intervals along the lines over the shadow. -/
private theorem missed_volume (hU : Body U) (he : ‖e‖ = 1) (f : Frame e) (hH : 0 < H)
    {Q : Set (ℝ × E (d-1))} (hQ : MeasurableSet Q)
    (hm : ∀ s y, (s,y) ∈ Q → y ∈ sectionAt U f s ∧
      ∃ x ∈ Icc (s-H) (s+H), y ∉ sectionAt U f x) :
    volume.real Q ≤ 2*H*vol (shadow U f) := by
  obtain ⟨R,hR⟩ := hU.2.2.1.subset_ball 0
  have ho : IsOpen (shadow U f) := isOpen_iUnion (Slice.open_section hU.1 f)
  have hf : volume (shadow U f) ≠ ⊤ := measure_ne_top_of_subset
    (iUnion_subset (sectionAt_subset_ball he f hR)) measure_ball_lt_top.ne
  have hvol : volume Q ≤ ENNReal.ofReal (2*H) * volume (shadow U f) := by
    rw [Measure.volume_eq_prod,Measure.prod_apply_symm hQ,
      ← lintegral_indicator_const ho.measurableSet]
    refine lintegral_mono fun y => ?_
    by_cases hy : y ∈ shadow U f
    · rw [indicator_of_mem hy]
      let S := {s | y ∈ sectionAt U f s}
      have hs : S ⊆ Icc (-R) R := by
        intro s h
        have hn := mem_ball_zero_iff.mp (hR (show f.point (s,y) ∈ U from h))
        have ha : |s| ≤ ‖f.point (s,y)‖ :=
          (WithLp.norm_fst_le ℝ (WithLp.toLp 2 (s,y))).trans_eq
            ((f.join he).norm_map (WithLp.toLp 2 (s,y))).symm
        exact abs_le.mp (ha.trans hn.le)
      have hc : Convex ℝ S := by
        intro s hs x hx a b ha hb hab
        have h := hU.2.2.2 (show s • e + f.trans y ∈ U from hs)
          (show x • e + f.trans y ∈ U from hx) ha hb hab
        rw [smul_add,smul_add,add_add_add_comm,← add_smul,hab,one_smul,
          smul_smul,smul_smul,← add_smul] at h
        exact h
      exact missed_length hH hc (bddBelow_Icc.mono hs) (bddAbove_Icc.mono hs)
        fun s hs => hm s y hs
    · have hem : (fun s => (s,y)) ⁻¹' Q = ∅ :=
        eq_empty_of_forall_notMem fun s hs => hy (mem_iUnion.mpr ⟨s,(hm s y hs).1⟩)
      rw [hem,measure_empty,indicator_of_notMem hy]
  simpa only [Measure.real,vol,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (mul_nonneg zero_le_two hH.le)] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf) hvol

/-- In each slab choose any interior section as its wall. All openings
together cost at most two slab widths times the projected volume. -/
theorem convex_opening (hU : Body U) (he : ‖e‖ = 1) (f : Frame e) (hH : 0 < H)
    {n : ℕ} (a : ℕ → ℝ) (ha : ∀ i < n, a i < a (i+1))
    (hw : ∀ i < n, a (i+1)-a i ≤ H) (w : ℕ → WallSection (d-1) t η)
    (hx : ∀ i < n, (w i).σ = 0 ∧ ∃ x ∈ Ioo (a i) (a (i+1)), (w i).K = sectionAt U f x) :
    ∑ i ∈ Finset.range n, openingVolume U f (a i) (a (i+1)) (w i) ≤
      2*H*vol (shadow U f) := by
  let Q := (f.point ⁻¹' U) ∩ ⋃ i ∈ Finset.range n, Ioc (a i) (a (i+1)) ×ˢ (w i).Kᶜ
  have hQ : MeasurableSet Q := (hU.1.measurableSet.preimage f.continuous_point.measurable).inter
    ((Finset.range n).measurableSet_biUnion fun i _ =>
      measurableSet_Ioc.prod (w i).coreOpen.measurableSet.compl)
  have hf : (volume.prod volume) Q ≠ ⊤ := measure_ne_top_of_subset inter_subset_left
    (((f.measure_preserving he).measure_preimage hU.1.measurableSet.nullMeasurableSet).trans_ne
      hU.2.2.1.measure_lt_top.ne)
  let g := fun s => volume.real (Prod.mk s ⁻¹' Q)
  have hi : Integrable g := Measure.integrable_measure_prodMk_left hQ hf
  have hg : (∫ s, g s) = volume.real Q :=
    (integral_toReal (measurable_measure_prodMk_left hQ).aemeasurable
      (Measure.ae_measure_lt_top hQ hf)).trans (congrArg ENNReal.toReal (Measure.prod_apply hQ).symm)
  have hstep (i) (hi' : i < n) :
      openingVolume U f (a i) (a (i+1)) (w i) ≤ ∫ s in a i..a (i+1), g s := by
    rw [intervalIntegral.integral_of_le (ha i hi').le]
    have hwi := (section_opening_integrable hU.1 hU.2.2.1 he f (w i).coreOpen (w i).σ
      (a i) (a (i+1))).1
    refine setIntegral_mono_on hwi hi.integrableOn measurableSet_Ioc ?_
    intro s hs
    have hsub : ((w i).K ∪ sectionAt U f s) \ (w i).K ⊆ Prod.mk s ⁻¹' Q := by
      intro y hy
      exact ⟨hy.1.resolve_left hy.2,mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr hi',hs,hy.2⟩⟩
    obtain ⟨R,hR⟩ := hU.2.2.1.subset_ball 0
    have hfin : volume (Prod.mk s ⁻¹' Q) ≠ ⊤ := measure_ne_top_of_subset
      (fun _ hy => sectionAt_subset_ball he f hR s hy.1) measure_ball_lt_top.ne
    simpa [opened,(hx i hi').1,Measure.real,g,vol] using measureReal_mono hsub hfin
  have hinc : a 0 ≤ a n :=
    (strictMonoOn_Iic_of_lt_succ ha).monotoneOn (Nat.zero_le n) self_mem_Iic (Nat.zero_le n)
  refine (Finset.sum_le_sum fun i hi => hstep i (Finset.mem_range.mp hi)).trans ?_
  rw [intervalIntegral.sum_integral_adjacent_intervals (a := a) (n := n)
    (fun _ _ => hi.intervalIntegrable),intervalIntegral.integral_of_le hinc]
  refine (setIntegral_le_integral hi (Eventually.of_forall fun _ => measureReal_nonneg)).trans ?_
  rw [hg]
  refine missed_volume hU he f hH hQ ?_
  rintro s y ⟨hs,hy⟩
  obtain ⟨i,hi,⟨hs₁,hs₂⟩,hn⟩ := mem_iUnion₂.mp hy
  have hin := Finset.mem_range.mp hi
  obtain ⟨_,x,⟨hx₁,hx₂⟩,hk⟩ := hx i hin
  refine ⟨hs,x,⟨?_,?_⟩,by rw [← hk]; exact hn⟩
  · exact sub_le_comm.mpr ((sub_le_sub hs₂ hx₁.le).trans (hw i hin))
  · exact sub_le_iff_le_add'.mp ((sub_le_sub hx₂.le hs₁.le).trans (hw i hin))

end DrumProof.LongSlab
