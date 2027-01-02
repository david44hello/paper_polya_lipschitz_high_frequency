-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.Gaps
public import DrumProof.Variation
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof
open MeasureTheory Set
open scoped ENNReal symmDiff

namespace Slice
open Grid
variable {U : Set (E 2)} {e : E 2} {r : ℝ}

/-- Thicken each section along the transverse line of the frame. -/
def transThick (f : Frame e) (r : ℝ) (U : Set (E 2)) : Set (E 2) :=
  ⋃ t ∈ Ioo (-r) r, shift U (t • f.trans (EuclideanSpace.single 0 1))

private theorem open_shift (ho : IsOpen U) (q : E 2) : IsOpen (shift U q) := by
  rw [shift_preimage]
  exact ho.preimage (continuous_id.add continuous_const)

theorem transThick_open (ho : IsOpen U) (f : Frame e) (r : ℝ) :
    IsOpen (transThick f r U) :=
  isOpen_iUnion fun _ => isOpen_iUnion fun _ => open_shift ho _

theorem section_transThick (U : Set (E 2)) (f : Frame e) (r x : ℝ) :
    sectionAt (transThick f r U) f x = Metric.thickening r (sectionAt U f x) := by
  let v : E 1 := EuclideanSpace.single 0 1
  have hv (t : ℝ) : ‖t • v‖ = |t| := by simp [norm_smul,v]
  ext y
  change f.point (x,y) ∈ (⋃ t ∈ Ioo (-r) r, shift U (t • f.trans v)) ↔ _
  rw [mem_iUnion₂,Metric.mem_thickening_iff]
  constructor
  · rintro ⟨t,ht,hy⟩
    rw [← map_smul,f.translate_normal] at hy
    refine ⟨y - t • v,hy,?_⟩
    rw [dist_eq_norm,sub_sub_cancel,hv]
    exact abs_lt.mpr ht
  · rintro ⟨z,hz,hd⟩
    have ht : (y-z) 0 • v = y-z := by
      simpa only [Fin.sum_univ_one,v] using Variation.basis_decomp (d := 1) (y-z)
    rw [dist_eq_norm,← ht,hv] at hd
    refine ⟨(y-z) 0,abs_lt.mp hd,?_⟩
    rw [← map_smul,f.translate_normal,ht,sub_sub_cancel]
    exact hz

private theorem adjacent_shifts (hU : Drum U) (hp : FinitePerimeter U)
    {z : E 2} (hz : ‖z‖ ≤ 1) {a b : ℝ} (hab : a < b) :
    volume (shift U (a • z) ∆ shift U (b • z)) ≤ ENNReal.ofReal ((b-a)*perimeter U) := by
  have hf : volume (shift U (a • z) ∆ shift U (b • z)) ≠ ⊤ :=
    measure_ne_top_of_subset symmDiff_subset_union
      (measure_union_ne_top (shift_finite hU.2.2 _) (shift_finite hU.2.2 _))
  have hc : crossArea U 0 ≤ perimeter U :=
    csSup_le_csSup hp ⟨0,zero_cross _ _⟩ (crossFluxes_subset _ _)
  have hm := Variation.segment hU.finiteOpen (hp.cross 0) z (by simp) hz (sub_pos.mpr hab)
  rw [Variation.shiftGap_eq_change,mul_comm] at hm
  refine (ENNReal.ofReal_toReal hf).symm.le.trans (ENNReal.ofReal_le_ofReal ?_)
  change vol (shift U (a • z) ∆ shift U (b • z)) ≤ _
  rw [show b • z = a • z + (b-a) • z by rw [← add_smul,add_sub_cancel],
    shift_add,vol_shift_diff]
  exact hm.trans (mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hab.le))

/-- Include the right endpoint so that inserting a new largest parameter
only costs the change between the two adjacent translates. -/
private theorem finite_shifts (hU : Drum U) (hp : FinitePerimeter U)
    {z : E 2} (hz : ‖z‖ ≤ 1) {a b : ℝ} (hab : a < b) (s : Finset ℝ)
    (hs : ∀ t ∈ s, t ∈ Ioo a b) :
    volume (shift U (b • z) ∪ ⋃ t ∈ (s : Set ℝ), shift U (t • z)) ≤
      ENNReal.ofReal (vol U + (b-a)*perimeter U) := by
  induction s using Finset.induction_on_max generalizing b with
  | empty =>
    simp only [Finset.coe_empty,biUnion_empty,union_empty,measure_shift]
    exact (ENNReal.ofReal_toReal hU.2.2).symm.le.trans (ENNReal.ofReal_le_ofReal
      (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hab.le) (perimeter_nonneg hp))))
  | insert t s hmax ih =>
    have ht := hs t (Finset.mem_insert_self ..)
    have hi := ih ht.1 (fun u hu => ⟨(hs u (Finset.mem_insert_of_mem hu)).1,hmax u hu⟩)
    have hd := adjacent_shifts hU hp hz ht.2
    rw [Finset.coe_insert,biUnion_insert]
    have hsub : ∀ A B C : Set (E 2), B ∪ (A ∪ C) ⊆ (A ∆ B) ∪ (A ∪ C) := by
      intro A B C
      rw [symmDiff_def]
      tauto_set
    refine (measure_mono (hsub _ _ _)).trans ((measure_union_le _ _).trans
      ((add_le_add hd hi).trans_eq ?_))
    rw [← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr ht.2.le) (perimeter_nonneg hp))
      (add_nonneg (vol_nonneg U) (mul_nonneg (sub_nonneg.mpr ht.1.le) (perimeter_nonneg hp)))]
    congr 1
    ring

/-- Compact subsets of the open thickening have finite covers by translates.
The gaps between consecutive parameters total at most twice the radius. -/
theorem transThick_volume (hU : Drum U) (hp : FinitePerimeter U) (f : Frame e)
    (hr : 0 < r) :
    volume (transThick f r U) ≠ ⊤ ∧ vol (transThick f r U) ≤ vol U + 2*r*perimeter U := by
  let z := f.trans (EuclideanSpace.single 0 1)
  have hz : ‖z‖ ≤ 1 := by simp [z]
  have h : volume (transThick f r U) ≤ ENNReal.ofReal (vol U + 2*r*perimeter U) := by
    rw [(transThick_open hU.1 f r).measure_eq_iSup_isCompact volume]
    refine iSup_le fun K => iSup_le fun hK => iSup_le fun hc => ?_
    obtain ⟨s,hs,hfin,hcov⟩ := hc.elim_finite_subcover_image
      (b := Ioo (-r) r) (c := fun t => shift U (t • z)) (fun _ _ => open_shift hU.1 _) hK
    have hb := finite_shifts hU hp hz (neg_lt_self hr) hfin.toFinset
      (fun _ ht => hs (hfin.mem_toFinset.mp ht))
    rw [hfin.coe_toFinset,sub_neg_eq_add,← two_mul] at hb
    exact (measure_mono (hcov.trans subset_union_right)).trans hb
  have hn := add_nonneg (vol_nonneg U) (mul_nonneg (by positivity : 0 ≤ 2*r)
    (perimeter_nonneg hp))
  exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top h,
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal hn)⟩

end Slice
end DrumProof
