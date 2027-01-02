-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.ProfileMeasurable
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace Slice
open TopologicalSpace Grid
variable {m d : ℕ} {S : Set (E m)} {U : Set (E d)} {e : E d}

theorem essential_union (S : Set (E m)) :
    essentialInterior S = ⋃ B ∈ {B : countableBasis (E m) | volume (B.val \ S) = 0}, B.val := by
  ext x
  constructor
  · rintro ⟨r,hr,hvol⟩
    obtain ⟨b,hb,hx,hs⟩ := (isBasis_countableBasis (E m)).exists_subset_of_mem_open
      (Metric.mem_ball_self hr : x ∈ Metric.ball x r) Metric.isOpen_ball
    exact mem_iUnion₂.mpr ⟨⟨b,hb⟩,measure_mono_null (sdiff_subset_sdiff_left hs) hvol,hx⟩
  · intro hx
    obtain ⟨b,hb,hx⟩ := mem_iUnion₂.mp hx
    obtain ⟨r,hr,h⟩ := Metric.isOpen_iff.mp (isOpen_of_mem_countableBasis b.property) x hx
    exact ⟨r,hr,measure_mono_null (sdiff_subset_sdiff_left h) hb⟩

theorem essential_volume (ho : IsOpen S) : volume (essentialInterior S) = volume S := by
  have hsub : S ⊆ essentialInterior S := by
    intro x hx
    obtain ⟨r,hr,h⟩ := Metric.isOpen_iff.mp ho x hx
    exact ⟨r,hr,by rw [sdiff_eq_empty.mpr h,measure_empty]⟩
  have hz : volume (essentialInterior S \ S) = 0 := by
    let : Countable (countableBasis (E m)) := (countable_countableBasis _).to_subtype
    rw [essential_union,iUnion_sdiff]
    apply measure_iUnion_null
    intro b
    rw [iUnion_sdiff]
    exact measure_iUnion_null fun h => h
  have h := measure_sdiff_add_inter (μ := volume) (s := essentialInterior S) ho.measurableSet
  rwa [inter_eq_self_of_subset_right hsub,hz,zero_add,eq_comm] at h

theorem essential_family (ho : IsOpen U) (f : Frame e) :
    OpenFamily (fun t => essentialInterior (sectionAt U f t)) := by
  refine ⟨countableBasis (E (d-1)),(countable_countableBasis _).to_subtype,
    Subtype.val,fun b => {t | volume (b.val \ sectionAt U f t) = 0},
    fun i => isOpen_of_mem_countableBasis i.property,?_,fun t => essential_union _⟩
  intro b
  have hm : MeasurableSet ((Prod.snd ⁻¹' b.val) \ (f.point ⁻¹' U)) :=
    ((isOpen_of_mem_countableBasis b.property).measurableSet.preimage measurable_snd).diff
      (ho.preimage f.continuous_point).measurableSet
  exact measurableSet_eq_fun (measurable_measure_prodMk_left (ν := volume) hm)
    measurable_const

theorem actual_family (ho : IsOpen U) (f : Frame e) : OpenFamily (sectionAt U f) := by
  let C := fun B : countableBasis (E (d-1)) =>
    {t | IsCompact (closure B.val) ∧ closure B.val ⊆ sectionAt U f t}
  refine ⟨countableBasis (E (d-1)),(countable_countableBasis _).to_subtype,
    Subtype.val,C,fun i => isOpen_of_mem_countableBasis i.property,?_,?_⟩
  · intro b
    apply IsOpen.measurableSet
    rw [isOpen_iff_mem_nhds]
    rintro t ⟨hc,hs⟩
    have hh : ({t} : Set ℝ) ×ˢ closure b.val ⊆ f.point ⁻¹' U := by
      rintro ⟨s,y⟩ ⟨hx,hy⟩
      change s = t at hx
      subst s
      exact hs hy
    obtain ⟨P,Q,hP,_,htP,hKQ,hPQ⟩ :=
      generalized_tube_lemma isCompact_singleton hc (ho.preimage f.continuous_point) hh
    exact mem_of_superset (hP.mem_nhds (htP rfl))
      (fun s hsp => ⟨hc,fun y hy => hPQ (show (s,y) ∈ P ×ˢ Q from ⟨hsp,hKQ hy⟩)⟩)
  · intro t
    ext x
    constructor
    · intro hx
      obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp (open_section ho f t) x hx
      obtain ⟨b,hb,hx',hsub⟩ := (isBasis_countableBasis (E (d-1))).exists_subset_of_mem_open
        (Metric.mem_ball_self (half_pos hr) : x ∈ Metric.ball x (r/2)) Metric.isOpen_ball
      have he := (closure_minimal (hsub.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall)
      have hc := (isCompact_closedBall x (r/2)).of_isClosed_subset isClosed_closure he
      have hh := he.trans ((Metric.closedBall_subset_ball (half_lt_self hr)).trans hs)
      exact mem_iUnion₂.mpr ⟨⟨b,hb⟩,⟨hc,hh⟩,hx'⟩
    · intro hx
      obtain ⟨b,hb,hy⟩ := mem_iUnion₂.mp hx
      exact hb.2 (subset_closure hy)

end Slice
end DrumProof
