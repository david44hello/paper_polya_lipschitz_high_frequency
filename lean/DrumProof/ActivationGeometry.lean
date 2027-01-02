-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.ShortIntervals
public import Mathlib.MeasureTheory.Measure.ContinuousPreimage
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof
open MeasureTheory Set Filter
open scoped symmDiff ENNReal InnerProductSpace Topology

namespace Grid
variable {d : ℕ} {U : Set (E d)} {e : E d} {H α : ℝ} {f : Frame e}
  {A : Index d → Set ℝ}

def rowSet (A : Index d → Set ℝ) (H : ℝ) : Set (ProductSpace d) :=
  ⋃ j : Index d, A j ×ˢ cube H j

theorem duration_volume (hb : Bornology.IsBounded U) (he : ‖e‖ = 1) (hH : 0 < H)
    (ha : 0 < α) (hm : ∀ j, MeasurableSet (A j))
    (hs : ∀ j, A j ⊆ active U f H α j) :
    volume.real (rowSet A H) = H^(d-1) * duration A := by
  classical
  let s := (finite_active hb he hH ha f).toFinset
  obtain ⟨R,hR⟩ := hb.subset_ball 0
  have hf (j) : volume (A j) ≠ ⊤ :=
    measure_ne_top_of_subset ((hs j).trans (active_inside hR he hH ha f j)) (by simp)
  have hz : ∀ j ∉ s, A j = ∅ := by
    intro j hj
    apply Set.eq_empty_of_forall_notMem
    intro t ht
    exact hj ((finite_active hb he hH ha f).mem_toFinset.mpr ⟨t,hs j ht⟩)
  let B := fun j => A j ×ˢ cube H j
  have heq : rowSet A H = ⋃ j ∈ s, B j := by
    apply Set.Subset.antisymm
    · refine iUnion_subset fun j => ?_
      by_cases hj : j ∈ s
      · exact fun _ h => mem_iUnion₂.mpr ⟨j,hj,h⟩
      simp [hz j hj]
    exact iUnion₂_subset fun j _ => subset_iUnion B j
  have hd : PairwiseDisjoint (↑s : Set (Index d)) B := by
    intro i _ j _ hij
    exact disjoint_left.mpr fun z hi hj => disjoint_left.mp (cube_disjoint hH hij) hi.2 hj.2
  have hfin (i) : volume (B i) ≠ ⊤ := by
    unfold B
    rw [Measure.volume_eq_prod,Measure.prod_prod]
    exact ENNReal.mul_ne_top (hf i) (cube_finite _ _)
  have ht (t : ℝ) : ∑' j, (A j).indicator (1 : ℝ → ℝ) t =
      ∑ j ∈ s, (A j).indicator 1 t :=
    tsum_eq_sum fun i hi => by simp [hz i hi]
  have hi (j) : Integrable ((A j).indicator (1 : ℝ → ℝ)) :=
    (integrableOn_const (hf j) (C := (1:ℝ))).integrable_indicator (hm j)
  rw [heq,measureReal_biUnion_finset hd (fun i _ => (hm i).prod (cube_open _ _).measurableSet)
    (fun i _ => hfin i)]
  unfold duration
  simp_rw [ht]
  rw [integral_finsetSum s (fun i _ => hi i),Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hv : volume.real (cube H i) = H^(d-1) := cube_vol hH i
  rw [integral_indicator_one (hm i),← hv, mul_comm]
  exact measureReal_prod_prod _ _

theorem Activation.subset (h : Activation U f H α A) (j : Index d) : A j ⊆ active U f H α j := by
  intro t ht
  obtain ⟨_,_,hmem,_,_,hs,_⟩ := (h j).2 t ht
  exact hs hmem

def partialTimes (U : Set (E d)) {e : E d} (f : Frame e) (H : ℝ) (A : Index d → Set ℝ) :=
  fun j => A j \ active U f H (1/2) j

theorem partial_cover (hH : 0 < H) (h : Activation U f H α A) :
    rowSet (partialTimes U f H A) H ⊆ errorSet U f H α ∪ errorSet U f H (1/2) := by
  rintro ⟨t,y⟩ ht
  obtain ⟨j,⟨hx,hn⟩,hy⟩ := mem_iUnion.mp ht
  by_cases hz : (t,y) ∈ f.point ⁻¹' U
  · exact .inr (.inl ⟨hz,fun hm => hn ((marked_mem hH hy).mp hm)⟩)
  · exact .inl (.inr ⟨(marked_mem hH hy).mpr (h.subset j hx),hz⟩)

theorem partial_bound (hU : Drum U) (hb : Bornology.IsBounded U) (he : ‖e‖ = 1) (hH : 0 < H)
    (ha : 0 < α) (ha' : α ≤ 1/2) (h : Activation U f H α A) :
    duration (partialTimes U f H A) ≤
      ((errorConst d H α + errorConst d H (1/2)) / H^(d-1)) * transverse U e 1 := by
  let B := partialTimes U f H A
  have hm (i) : MeasurableSet (B i) :=
    (h i).1.measurableSet.diff (active_open hU.1 f hH (by norm_num : (0:ℝ)<1/2) i).measurableSet
  have hs (i) : B i ⊆ active U f H α i := sdiff_subset.trans (h.subset i)
  have hl := (measure_mono (μ := volume) (partial_cover hH h)).trans
    ((measure_union_le _ _).trans (add_le_add
      (error_bound hU he f hH ha ha') (error_bound hU he f hH (by norm_num) le_rfl)))
  have hw := transverse_nn hU.2.2 e
  have hv := vol_nonneg (shifts (d-1) H)
  have hn : 0 ≤ errorConst d H α := by unfold errorConst; positivity
  have hn' : 0 ≤ errorConst d H (1/2) := by unfold errorConst; positivity
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul] at hl
  have hx := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hl).trans_eq (ENNReal.toReal_ofReal (by positivity))
  rw [div_mul_eq_mul_div,le_div_iff₀' (by positivity),← duration_volume hb he hH ha hm hs]
  exact hx

end Grid
end DrumProof
