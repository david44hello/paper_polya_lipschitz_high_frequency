-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.RowCore
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

set_option autoImplicit false

variable {d n : ℕ} {H : ℝ} {s : Finset (Row n)}

-- The translation triangle needs only finite volume, so it also covers empty rows.
private theorem change_sum_le {ι : Type} {U : Set (E d)} (hU : volume U ≠ ⊤)
    (q : ι → E d) (t : Finset ι) :
    change U (∑ i ∈ t, q i) ≤ ∑ i ∈ t, change U (q i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [change,shift,vol]
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    unfold change
    refine (vol_triangle (shift_finite hU (q i)) hU _).trans ?_
    rw [shift_add, vol_shift_diff]
    exact add_le_add le_rfl ih

private theorem change_offset_le (U : Set (E d)) (q : E d) (b : Fin 3) :
    change U (((b : ℝ) - 1) • q) ≤ change U q := by
  have hb : (b : ℝ) - 1 = -1 ∨ (b : ℝ) - 1 = 0 ∨ (b : ℝ) - 1 = 1 := by
    fin_cases b <;> norm_num
  rcases hb with h|h|h
  · rw [h, neg_one_smul, change_neg]
  · rw [h, zero_smul, show change U 0 = 0 by simp [change,shift,vol]]
    exact vol_nonneg _
  · rw [h, one_smul]

/-- Each transverse coordinate of the motion costs at most one face translation. -/
theorem motion_le_faceCost (hs : separatedRows s) (hH : 0 < H) (a : Offset n) :
    vol (baseRegion H s ∆ shift (baseRegion H s) (motion H a)) ≤ faceCost H s := by
  refine (change_sum_le (baseRegion_finite hs hH) (fun i : Fin n =>
    ((a i : ℝ) - 1) • (H • EuclideanSpace.single i.succ (1 : ℝ))) Finset.univ).trans ?_
  exact Finset.sum_le_sum fun i _ => change_offset_le _ _ (a i)

theorem motion_symmDiff_finite (hs : separatedRows s) (hH : 0 < H) (a : Offset n) :
    volume (baseRegion H s ∆ shift (baseRegion H s) (motion H a)) ≠ ⊤ := by
  have hv := baseRegion_finite hs hH
  exact measure_ne_top_of_subset symmDiff_subset_union
    (measure_union_ne_top hv (shift_finite hv _))

end DrumProof.Grid.Frequency
