-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.MajorityWindow
public import DrumProof.SectionBudget
public import DrumProof.NearMajority
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

open Frequency

variable {d : ℕ} {F : Set (E d)} {e : E d} {f : Frame e} {H t : ℝ}

/-- The discrepancy and the entire unit boundary tube are covered
by the same large-disagreement set. -/
theorem majority_cost (ho : IsOpen F) (hh : 0 < H) :
    let K := majorityWindow F f H t
    let S := sectionAt F f t
    ∀ y ∈ (S ∆ K) ∪ tube K 1, ENNReal.ofReal (1/2 * H^(d-1)) ≤
      volume {q | ((t,y),q) ∈ disagreements F f (H+4)} := by
  intro K S y hy
  by_cases h : y ∈ S
  · have hn : y ∈ Kᶜ ∪ tube K 1 := by
      rcases hy with (⟨_,hn⟩|⟨_,hn⟩)|hu
      · exact Or.inl hn
      · exact (hn h).elim
      exact Or.inr hu
    obtain ⟨w,hw,j,hj,hl⟩ := minority_near hh hn
    exact near_minority ho hh hj hw h hl
  have hn : y ∈ K ∪ tube K 1 := by
    rcases hy with (⟨hs,_⟩|⟨hk,_⟩)|hu
    · exact (h hs).elim
    · exact Or.inl hk
    exact Or.inr hu
  obtain ⟨w,hw,j,hj,hl⟩ := majority_near hn
  exact near_majority ho hh hj hw h hl

def enlarged (F : Set (E d)) {e : E d} (f : Frame e) (H t : ℝ) :=
  sectionAt F f t ∪ majorityWindow F f H t

theorem enlarged_open (ho : IsOpen F) : IsOpen (enlarged F f H t) :=
  (Slice.open_section ho f t).union majority_open

structure HeightControl (F : Set (E d)) {e : E d} (f : Frame e) (H t p : ℝ) : Prop where
  finite : volume (enlarged F f H t) ≠ ⊤
  tubeFinite : volume (tube (majorityWindow F f H t) 1) ≠ ⊤
  tubeSmall : vol (tube (majorityWindow F f H t) 1) ≤ p / 4
  extra : vol (enlarged F f H t ∆ majorityWindow F f H t) ≤ p / 4
  bulk : vol (enlarged F f H t) ≤ vol (sectionAt F f t) + p / 4

private theorem height_control (hv : volume (sectionAt F f t) ≠ ⊤) {p : ℝ}
    (h : let K := majorityWindow F f H t
         let D := (sectionAt F f t ∆ K) ∪ tube K 1
         volume D ≠ ⊤ ∧ vol D ≤ p) : HeightControl F f H t (4*p) := by
  let K := majorityWindow F f H t
  let E' := sectionAt F f t
  let D := (E' ∆ K) ∪ tube K 1
  have hd : volume D ≠ ⊤ := h.1
  have hs : vol D ≤ p := h.2
  have hb : enlarged F f H t ⊆ E' ∪ D := by
    change E' ∪ K ⊆ E' ∪ ((E' ∆ K) ∪ tube K 1)
    rw [symmDiff_def]
    tauto_set
  have hu : volume (E' ∪ D) ≠ ⊤ := measure_union_ne_top hv hd
  have he : enlarged F f H t ∆ K ⊆ D := by
    change (E' ∪ K) ∆ K ⊆ (E' ∆ K) ∪ tube K 1
    simp only [symmDiff_def]
    tauto_set
  have ht : tube K 1 ⊆ D := subset_union_right
  have hp : 4*p/4 = p := by ring
  refine ⟨measure_ne_top_of_subset hb hu,measure_ne_top_of_subset ht hd,?_,?_,?_⟩
  · rw [hp]
    exact (measureReal_mono ht hd).trans hs
  · rw [hp]
    exact (measureReal_mono he hd).trans hs
  rw [hp]
  exact (measureReal_mono hb hu).trans
    ((measureReal_union_le E' D).trans (add_le_add le_rfl hs))

/-- The integrable majorant can be fixed before the choice of active intervals,
the potential strength or the trial space. -/
theorem majority_budget (d : ℕ) (hh : 0 < H) :
    ∃ B : ℝ, 0 < B ∧ ∀ {F : Set (E d)} (hF : Drum F) {e : E d}, ‖e‖ = 1 →
      ∀ f : Frame e, ∃ p : ℝ → ℝ, (∀ t, 0 ≤ p t) ∧ Integrable p ∧
        (∫ t, p t) ≤ B * transverse F e 1 ∧ ∀ᵐ t : ℝ, HeightControl F f H t (p t) := by
  obtain ⟨B,hB,h⟩ := section_budget d (H+4) (show 0 < 1/2 * H^(d-1) by positivity)
  refine ⟨4*B,by positivity,?_⟩
  intro F hF e he f
  obtain ⟨p,hp,hi,hb,ha⟩ := h hF he f
  refine ⟨fun t => 4*p t,fun t => mul_nonneg (by norm_num) (hp t),hi.const_mul _,?_,?_⟩
  · rw [integral_const_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left hb (by norm_num)
  filter_upwards [ha,(Slice.section_volume hF he f).2.2] with t ht hv
  apply height_control hv
  exact ht _ (((Slice.open_section hF.1 f t).measurableSet.symmDiff
    majority_open.measurableSet).union (tube_measurable _ _)) (majority_cost hF.1 hh)

end DrumProof.Grid
