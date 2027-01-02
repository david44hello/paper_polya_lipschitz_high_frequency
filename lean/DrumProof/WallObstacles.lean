-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.CopyRegion
public import DrumProof.RowSpectrum
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Metric
open scoped ENNReal

set_option autoImplicit false

variable {n : ℕ} {H η r : ℝ} {s : Finset (Row n)}

def obstacles (H η : ℝ) (s : Finset (Row n)) :=
  (copied H η s)ᶜ ∪ frontier (joined H s)

theorem obstacles_closed : IsClosed (obstacles H η s) :=
  (copied_open H η s).isClosed_compl.union isClosed_frontier

theorem obstacles_compl_subset : (obstacles H η s)ᶜ ⊆ copied H η s := by
  rw [obstacles, compl_union, compl_compl]
  exact inter_subset_left

/-- The frontier of the open join has empty interior, so every obstacle
inside the copy lies on the frontier of the obstacle set. -/
theorem obstacles_cover : ∀ r > 0, copied H η s ∩ obstacles H η s ⊆ tube (obstacles H η s) r := by
  intro r hr x hx
  have he : interior (frontier (joined H s)) = ∅ := by
    rw [← frontier_compl, interior_frontier joined_open.isClosed_compl]
  refine mem_iUnion₂.mpr ⟨x,(mem_frontier_iff_notMem_interior hx.2).mpr ?_,mem_ball_self hr⟩
  rw [obstacles, interior_union_isClosed_of_interior_empty (copied_open H η s).isClosed_compl he]
  exact fun hi => interior_subset hi hx.1

private theorem obstacles_tube_subset :
    tube (obstacles H η s) r ⊆ tube (copied H η s) r ∪ tube (joined H s) r := by
  simp only [tube, ← thickening_eq_biUnion_ball, ← thickening_union]
  apply thickening_subset_of_subset
  unfold obstacles
  apply (frontier_union_subset _ _).trans
  rw [frontier_compl]
  exact union_subset_union inter_subset_left (inter_subset_right.trans isClosed_frontier.frontier_subset)

theorem obstacles_tube (hH : 10 ≤ H) (hη : 0 < η) (hη' : η < 1) (hs : separatedRows s) :
    volume (tube (obstacles H η s) 1) ≠ ⊤ ∧
    vol (tube (obstacles H η s) 1) ≤ (2*copyTubeCost n)*rowsSize H s := by
  obtain ⟨hK,hD,hpK,hpD⟩ := copy_tubes hH hη hη' hs
  have hf := measure_union_ne_top hD hK
  refine ⟨measure_ne_top_of_subset obstacles_tube_subset hf,?_⟩
  apply (measureReal_mono obstacles_tube_subset hf).trans
  apply (measureReal_union_le _ _).trans
  rw [mul_assoc, two_mul, rowsSize]
  exact add_le_add hpD hpK

theorem obstacles_tube_bounded (hH : 10 ≤ H) (hη : 0 < η) (hη' : η < 1) (hs : separatedRows s)
    (_hr : 0 < r) : Bornology.IsBounded (tube (obstacles H η s) r) := by
  have hK := joined_bounded hs (by linarith only [hH] : 0 < H)
  have hD : Bornology.IsBounded (copied H η s) := by
    refine Bornology.IsBounded.subset ?_ (copied_subset_iUnion_shift_thickening hH hη hη' hs)
    exact Bornology.isBounded_iUnion.mpr fun a =>
      (isometry_add_right (motion H a)).lipschitzWith.isBounded_image hK.thickening
  refine Bornology.IsBounded.subset ?_ obstacles_tube_subset
  simp only [tube, ← thickening_eq_biUnion_ball]
  exact (hD.closure.subset frontier_subset_closure).thickening.union
    (hK.closure.subset frontier_subset_closure).thickening

end DrumProof.Grid.Frequency
