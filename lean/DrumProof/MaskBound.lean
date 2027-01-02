-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.MaskColumns
public import DrumProof.DeletionBound
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Mask.Columns
open MeasureTheory Set Frequency
open scoped ENNReal Real

variable {d : ℕ} {ι : Type} [Fintype ι] {F : Set (E d)} {e : E d} {f : Frame e}
    {H α C h : ℝ} (w : Columns F f ι H α C h)

theorem region_bound :
    volume w.region ≠ ⊤ ∧ vol w.region ≤ 2*α*H^(d-1)*Fintype.card ι := by
  constructor
  · have hi (i) : volume (w.removeSet i) ≠ ⊤ :=
      measure_ne_top_of_subset (union_subset inter_subset_left inter_subset_left)
        (cube_finite H (w.cells i))
    simpa [region] using measure_biUnion_ne_top (μ := volume)
      (f := w.removeSet) (finite_univ (α := ι)) (fun i _ => hi i)
  apply (measureReal_iUnion_fintype_le w.removeSet).trans
  apply (Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => ends_volume (w.left i) (w.right i))).trans_eq
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,mul_comm]

def exceptional (Z : Set (E (d-1))) := Z ∪ w.region

theorem exceptional_bound {Z : Set (E (d-1))} (hz : volume Z ≠ ⊤) :
    volume (w.exceptional Z) ≠ ⊤ ∧
    vol (w.exceptional Z) ≤ vol Z + 2*α*H^(d-1)*Fintype.card ι :=
  ⟨(measure_union_le Z w.region).trans_lt (ENNReal.add_lt_top.mpr
      ⟨hz.lt_top,w.region_bound.1.lt_top⟩) |>.ne,
    (measureReal_union_le Z w.region).trans (add_le_add le_rfl w.region_bound.2)⟩

theorem mask_conditions [NeZero (d-1)] {S Z : Set (E (d-1))}
    (hS : MeasurableSet S) (hf : volume S ≠ ⊤) (hz : volume Z ≠ ⊤)
    {γ : ℝ} (hg : 0 < γ) (hg' : γ ≤ 1) :
    ∃ n : ℕ, n ≤ |lowCost (d-1)| * (vol Z + 2*α*H^(d-1)*Fintype.card ι) ∧
      ∃ A : sectionSpace hS →ₗ[ℝ] (Fin n → ℝ), ∀ v ∈ core hS, A v = 0 →
        ‖deleted w.region_measurable v.val‖ ≤ (3/√γ)*control γ (w.exceptional Z) v := by
  obtain ⟨ha,hb⟩ := w.exceptional_bound hz
  obtain ⟨n,hn,A,hA⟩ := deletion_conditions hS hf w.region_measurable ha subset_union_right hg hg'
  exact ⟨n,hn.trans (mul_le_mul (le_abs_self _) hb (vol_nonneg _) (abs_nonneg _)),A,hA⟩

end DrumProof.Grid.Mask.Columns
