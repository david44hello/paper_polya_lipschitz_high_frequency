-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.CopiedRows
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

set_option autoImplicit false

variable {n : ℕ} {H η : ℝ}

/-- A boundary point of the open set lies outside every copy of the core.
An interior point nearby selects a copy whose frontier is close. -/
theorem copied_tube_subset {K D : Set (E (n+1))}
    (hη : 0 < η) (hη' : η < 1) (ho : IsOpen D)
    (h₁ : ∀ a : Offset n, shift K (motion H a) ⊆ D)
    (h₂ : D ⊆ ⋃ a : Offset n, shift (thickening (3*η) K) (motion H a)) :
    tube D 1 ⊆ ⋃ a : Offset n, shift (tube K 5) (motion H a) := by
  intro v hv
  obtain ⟨y,hy,hvy⟩ := mem_iUnion₂.mp hv
  have hyD : y ∉ D := fun h => hy.2 (ho.interior_eq.symm ▸ h)
  obtain ⟨x,hx,hyx⟩ := Metric.mem_closure_iff.mp (frontier_subset_closure hy) η hη
  obtain ⟨a,ha⟩ := mem_iUnion.mp (h₂ hx)
  have hxa : x - motion H a ∈ thickening (3*η) K := by
    simpa only [shift_preimage,mem_preimage,sub_eq_add_neg] using ha
  obtain ⟨w,hw,hxw⟩ := mem_thickening_iff.mp hxa
  have hya : y - motion H a ∉ K := fun h =>
    hyD (h₁ a ⟨_,h,sub_add_cancel _ _⟩)
  have hd (p q : E (n+1)) : dist (p - motion H a) (q - motion H a) = dist p q := by
    rw [sub_eq_add_neg,sub_eq_add_neg,dist_add_right]
  have hyw : dist (y - motion H a) w < 4 := by
    apply (dist_triangle _ (x - motion H a) _).trans_lt
    rw [hd]
    linarith only [hyx,hxw,hη']
  obtain ⟨z,hz,hyz⟩ := mem_iUnion₂.mp (near_frontier hya hw hyw)
  refine mem_iUnion.mpr ⟨a,v - motion H a,?_,sub_add_cancel _ _⟩
  refine mem_iUnion₂.mpr ⟨z,hz,mem_ball.mpr ?_⟩
  apply (dist_triangle _ (y - motion H a) _).trans_lt
  rw [hd]
  linarith only [mem_ball.mp hvy,mem_ball.mp hyz]

/-- A cover by translated copies costs at most one volume per offset. -/
theorem shift_union_volume {U A : Set (E (n+1))} (hU : volume U ≠ ⊤)
    (hA : A ⊆ ⋃ a : Offset n, shift U (motion H a)) :
    volume A ≠ ⊤ ∧ vol A ≤ (Fintype.card (Offset n) : ℝ) * vol U := by
  have h : volume A ≤ ∑ _a : Offset n, volume U := by
    simpa only [measure_shift] using (measure_mono hA).trans
      (measure_iUnion_fintype_le volume (fun a : Offset n => shift U (motion H a)))
  have hf : (∑ _a : Offset n, volume U) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr (fun _ _ => hU)
  refine ⟨(h.trans_lt hf.lt_top).ne,(ENNReal.toReal_mono hf h).trans_eq ?_⟩
  rw [ENNReal.toReal_sum (fun _ _ => hU),Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rfl

end DrumProof.Grid.Frequency
