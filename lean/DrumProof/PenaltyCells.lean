-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.BallConditions
public import DrumProof.PhysicalMesh
import Mathlib.Tactic

set_option autoImplicit false

@[expose] public noncomputable section
namespace DrumProof.Grid.Mask.PhysicalSlice
open Set MeasureTheory Real Frequency
open scoped ENNReal symmDiff

variable {d : ℕ} [NeZero (d-1)] {F : Set (E d)} {e : E d} {f : Frame e}
    {I : Index d → Set ℝ} {H α ε q r γ l s t p A : ℝ}
    {V : Submodule ℝ (E d → ℝ)} (a : Prototype d α H γ ε q r)
    (g : Prototype.Rates d γ A) (w : PhysicalSlice F f I H α l s t p V)

/-- The part outside the majority window together with the column masks. -/
def penaltySet := (a.list w.b).exceptional (enlarged F f H t \ majorityWindow F f H t)

omit [NeZero (d-1)] in
theorem penalty_set :
    MeasurableSet (penaltySet a w) ∧ volume (penaltySet a w) ≠ ⊤ ∧
      vol (penaltySet a w) ≤ p + 2*α*H^(d-1)*activeCount I t := by
  let S := enlarged F f H t
  let K := majorityWindow F f H t
  have ho : IsOpen S := enlarged_open w.b.openSet
  have hk : IsOpen K := majority_open
  have hks : K ⊆ S := subset_union_right
  have hz : volume (S \ K) ≠ ⊤ := measure_ne_top_of_subset sdiff_subset w.regular.finite
  obtain ⟨hf,hv⟩ := (a.list w.b).exceptional_bound hz
  refine ⟨(ho.measurableSet.diff hk.measurableSet).union (a.list w.b).region_measurable, hf, ?_⟩
  rw [Fintype.card_fin, w.count] at hv
  refine hv.trans (add_le_add ?_ le_rfl)
  have hx : vol (S ∆ K) ≤ p / 4 := w.regular.extra
  rw [symmDiff_def, sdiff_eq_empty.mpr hks, union_empty] at hx
  linarith only [hx, vol_nonneg (S \ K)]

theorem sample_form (J : ℝ) (ν : Measure (E (d-1))) [IsFiniteMeasure ν] :
    (sample a g w J ν).u.L = sectionForm
      (hS := (enlarged_open (f := f) (H := H) (t := t) w.b.openSet).measurableSet)
      γ (penaltySet a w) := rfl

end DrumProof.Grid.Mask.PhysicalSlice
