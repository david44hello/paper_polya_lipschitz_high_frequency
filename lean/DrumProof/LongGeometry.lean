-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.ActivationGeometry
public import Mathlib.MeasureTheory.Measure.ContinuousPreimage
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof
open MeasureTheory Set Filter
open scoped symmDiff ENNReal InnerProductSpace Topology

namespace Grid
variable {d : ℕ} {U : Set (E d)} {e : E d} {H α : ℝ} {f : Frame e}

def longPart (U : Set (E d)) {e : E d} (f : Frame e) (H α : ℝ) : Set (ProductSpace d) :=
  marked U f H α \ rowSet (shortTimes U f H α) H

theorem longPart_measurable (ho : IsOpen U) (f : Frame e) (hH : 0 < H) (ha : 0 < α) :
    MeasurableSet (longPart U f H α) :=
  (marked_open ho f hH ha).measurableSet.diff
    (isOpen_iUnion (fun i => (short_open ho hH ha f i).prod (cube_open H i))).measurableSet

theorem short_set_finite (hb : Bornology.IsBounded U) (he : ‖e‖ = 1)
    (hH : 0 < H) (ha : 0 < α) (f : Frame e) :
    volume (rowSet (shortTimes U f H α) H) ≠ ⊤ := by
  classical
  let s := (finite_active hb he hH ha f).toFinset
  let B := fun j => shortTimes U f H α j ×ˢ cube H j
  have hsub : rowSet (shortTimes U f H α) H ⊆ ⋃ j ∈ s, B j := by
    intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    have hm := (finite_active hb he hH ha f).mem_toFinset.mpr ⟨x.1,hj.1.1⟩
    exact mem_iUnion₂.mpr ⟨j,hm,hj⟩
  obtain ⟨R,hR⟩ := hb.subset_ball 0
  refine measure_ne_top_of_subset hsub ((measure_biUnion_finset_le _ _).trans_lt ?_).ne
  apply ENNReal.sum_lt_top.mpr
  intro j _
  unfold B
  rw [Measure.volume_eq_prod,Measure.prod_prod]
  have hs : shortTimes U f H α j ⊆ Icc (-R) R :=
    fun _ hx => active_inside hR he hH ha f j hx.1
  exact (ENNReal.mul_ne_top (measure_ne_top_of_subset hs (by simp)) (cube_finite _ _)).lt_top

theorem long_error (hU : Drum U) (hb : Bornology.IsBounded U) (he : ‖e‖ = 1)
    (f : Frame e) (hH : 0 < H) (ha : 0 < α) (ha' : α ≤ 1/2) :
    volume.real ((f.point ⁻¹' U) ∆ longPart U f H α) ≤
      massShort U f H α + errorConst d H α * transverse U e 1 := by
  let S := rowSet (shortTimes U f H α) H
  have hs : ((f.point ⁻¹' U) ∆ longPart U f H α) ⊆ S ∪ errorSet U f H α := by
    unfold longPart errorSet
    exact fun x hx => by
      change x ∈ rowSet (shortTimes U f H α) H ∪ _; grind
  have hh := error_bound hU he f hH ha ha'
  have hne := short_set_finite hb he hH ha f
  have hfin := measure_union_ne_top hne (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hh)
  have ht : volume.real S = massShort U f H α :=
    (duration_volume hb he hH ha (fun j => (short_open hU.1 hH ha f j).measurableSet)
      (short_activation hU.1 hb he hH ha f).subset).trans (total_duration hU.1 hb he hH ha f).symm
  have hw := transverse_nn hU.2.2 e
  have hv := vol_nonneg (shifts (d-1) H)
  have hn : 0 ≤ errorConst d H α := by unfold errorConst; positivity
  refine (measureReal_mono hs hfin).trans ((measureReal_union_le _ _).trans (add_le_add ht.le ?_))
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hh).trans_eq (ENNReal.toReal_ofReal (by positivity))

theorem left_end_cost (hU : Drum U) (hb : Bornology.IsBounded U) (he : ‖e‖ = 1)
    (f : Frame e) (hH : 0 < H) (ha : 0 < α) :
    let s := (regular_of_bounded hU.1 hb he hH ha f).1.toFinset
    ∑ p ∈ s, occupied U f H p.1 (sInf p.2) ≤ α * massLong U f H α := by
  intro s
  obtain ⟨R,hR⟩ := hb.subset_ball 0
  have hh : ∀ p ∈ s, occupied U f H p.1 (sInf p.2) ≤ α * H^(d-1) := by
    rintro ⟨j,I⟩ hj
    obtain ⟨x,hx,hI,_⟩ := (regular_of_bounded hU.1 hb he hH ha f).1.mem_toFinset.mp hj
    have hi := active_inside hR he hH ha f j
    have h := (component_ends (active_open hU.1 f hH ha j) (bddBelow_Icc.mono hi)
      (bddAbove_Icc.mono hi) hx).2.1
    rw [hI]
    exact le_of_not_gt h
  have hcard : s.card = (longRows U f H α).ncard :=
    (Set.ncard_eq_toFinset_card _ (regular_of_bounded hU.1 hb he hH ha f).1).symm
  apply (Finset.sum_le_sum hh).trans
  rw [Finset.sum_const,nsmul_eq_mul,hcard,massLong]
  exact le_of_eq (by ring)

theorem long_finite (hU : Drum U) (he : ‖e‖ = 1) (f : Frame e)
    (hH : 0 < H) (ha : 0 < α) (ha' : α ≤ 1/2) :
    volume (longPart U f H α) ≠ ⊤ := by
  have hs : longPart U f H α ⊆ (f.point ⁻¹' U) ∪ errorSet U f H α := by
    intro x hx
    by_cases h : f.point x ∈ U
    · exact .inl h
    exact .inr (.inr ⟨hx.1,h⟩)
  apply measure_ne_top_of_subset hs
  exact measure_union_ne_top
    (((f.measure_preserving he).measure_preimage hU.1.measurableSet.nullMeasurableSet).trans_ne hU.2.2)
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (error_bound hU he f hH ha ha'))

def across (p : E (d-1)) (A : Set (ProductSpace d)) : Set (ProductSpace d) :=
  (fun z => z - (0,p)) ⁻¹' A

theorem across_vol (p : E (d-1)) {A : Set (ProductSpace d)} (ha : MeasurableSet A) :
    volume (across p A) = volume A := by
  exact ((measurePreserving_sub_right volume (0:ℝ)).prod
    (measurePreserving_sub_right volume p)).measure_preimage ha.nullMeasurableSet

theorem preimage_across (U : Set (E d)) (f : Frame e) (q : E (d-1)) :
    f.point ⁻¹' shift U (f.trans q) = across q (f.point ⁻¹' U) := by
  ext ⟨x,y⟩
  simp [across,f.translate_normal]

/-- The full-space transverse jump of the joined long rows, with the cost of
deleting the short rows charged only twice. A displacement of one grid step
in a coordinate direction counts the corresponding adjacent-cell differences. -/
theorem long_jump (hU : Drum U) (hb : Bornology.IsBounded U) (he : ‖e‖ = 1)
    (f : Frame e) (hH : 0 < H) (ha : 0 < α) (ha' : α ≤ 1/2)
    (p : E (d-1)) (hp : ‖p‖ ≤ H) :
    volume.real (longPart U f H α ∆ across p (longPart U f H α)) ≤
      2*massShort U f H α + (2*errorConst d H α + steps d (H+1)) * transverse U e 1 := by
  let K := longPart U f H α
  let F := f.point ⁻¹' U
  have hk : volume K ≠ ⊤ := long_finite hU he f hH ha ha'
  have hF : volume F = volume U :=
    (f.measure_preserving he).measure_preimage hU.1.measurableSet.nullMeasurableSet
  have hm : MeasurableSet F := (hU.1.preimage f.continuous_point).measurableSet
  have hnf := hF.trans_ne hU.2.2
  have h₁ := measureReal_symmDiff_le (across p K) hk hnf
  have h₂ := measureReal_symmDiff_le (across p K) hnf ((across_vol p hm).trans_ne hnf)
  have hx : volume.real (across p F ∆ across p K) = volume.real (F ∆ K) := by
    have heq : across p F ∆ across p K = across p (F ∆ K) := by
      simp only [across,preimage_symmDiff]
    rw [heq,Measure.real,across_vol p (hm.symmDiff (longPart_measurable hU.1 f hH ha))]
    rfl
  rw [hx] at h₂
  rw [symmDiff_comm K F] at h₁
  have hsh : MeasurableSet (shift U (f.trans p)) := by
    rw [shift_preimage]
    exact hU.1.measurableSet.preimage (measurable_id.add measurable_const)
  have hcomp : volume.real (F ∆ across p F) = change U (f.trans p) := by
    unfold F
    rw [← preimage_across,← preimage_symmDiff,Measure.real,(f.measure_preserving he).measure_preimage
      (hU.1.measurableSet.symmDiff hsh).nullMeasurableSet]
    rfl
  rw [hcomp] at h₂
  have hsmall : p ∈ shifts (d-1) (H+1) := by
    intro i
    exact ((PiLp.norm_apply_le p i).trans hp).trans_lt (lt_add_one _)
  have h₃ := change_transverse hU f hsmall
  have h₄ := long_error hU hb he f hH ha ha'
  change volume.real (F ∆ K) ≤ _ at h₄
  change volume.real (K ∆ across p K) ≤ _
  linarith only [h₁,h₂,h₃,h₄]

end Grid
end DrumProof
