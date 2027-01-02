-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.CopiedRows
public import DrumProof.JoinedTube
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

set_option autoImplicit false

variable {n : ℕ} {H η : ℝ} {s : Finset (Row n)} {D : Set (E (n+1))}

def copyExcessCost (n : ℕ) : ℝ :=
  (Fintype.card (Offset n) : ℝ) * (3 * borderCost n + 1)

theorem copyExcessCost_nonneg (n : ℕ) : 0 ≤ copyExcessCost n := by
  have hb := borderCost_pos n
  unfold copyExcessCost
  positivity

/-- A point added by a neighboring copy either came from the boundary tube
or changed membership under the translation of the original rows. -/
theorem copy_excess (hs : separatedRows s) (hH : 10 ≤ H) (hη : 0 < η) (hη' : η < 1)
    (h : D ⊆ ⋃ a : Offset n, shift (thickening (3*η) (joined H s)) (motion H a)) :
    volume (D \ joined H s) ≠ ⊤ ∧
    vol (D \ joined H s) ≤ copyExcessCost n * (η * boxCost H s + faceCost H s) := by
  have hpos : 0 < H := by linarith
  obtain ⟨ht,ht'⟩ := joined_tube hs (show 0 < 3*η by positivity)
    (show 3*η ≤ H by linarith)
  let B (a : Offset n) := (baseRegion H s ∆ shift (baseRegion H s) (motion H a)) ∪
    shift (tube (joined H s) (3*η)) (motion H a)
  have he (a : Offset n) : ∀ᵐ x : E (n+1),
      x + -motion H a ∈ joined H s ↔ x + -motion H a ∈ baseRegion H s :=
    (measurePreserving_add_right volume (-motion H a)).quasiMeasurePreserving.ae
      (joined_ae_baseRegion hs hpos)
  have hu : volume (D \ joined H s) ≤ volume (⋃ a, B a) := by
    apply measure_mono_ae
    filter_upwards [ae_all_iff.mpr he] with x hx
    rintro ⟨hxD,hxK⟩
    obtain ⟨a,ha⟩ := mem_iUnion.mp (h hxD)
    refine mem_iUnion.mpr ⟨a,?_⟩
    rw [shift_preimage,mem_preimage] at ha
    unfold B
    rw [symmDiff_def,shift_preimage,shift_preimage]
    by_cases hk : x + -motion H a ∈ joined H s
    · exact Or.inl (Or.inr ⟨(hx a).mp hk,fun hbase => hxK (baseRegion_subset_joined hs hbase)⟩)
    exact Or.inr (buffer_subset _ _ ⟨ha,hk⟩)
  have hf (a : Offset n) : volume (B a) ≠ ⊤ :=
    measure_union_ne_top (motion_symmDiff_finite hs hpos a) (shift_finite ht _)
  have hsum := hu.trans (measure_iUnion_fintype_le volume B)
  have hfin := ENNReal.sum_ne_top.mpr (fun a (_ : a ∈ Finset.univ) => hf a)
  refine ⟨(hsum.trans_lt hfin.lt_top).ne,?_⟩
  apply (ENNReal.toReal_mono hfin hsum).trans
  rw [ENNReal.toReal_sum (fun a _ => hf a)]
  have hb (a : Offset n) : (volume (B a)).toReal ≤
      (3 * borderCost n + 1) * (η * boxCost H s + faceCost H s) := by
    apply (measureReal_union_le _ _).trans
    change vol (_ ∆ _) + vol (shift (tube (joined H s) (3*η)) (motion H a)) ≤ _
    rw [show vol (shift (tube (joined H s) (3*η)) (motion H a)) =
      vol (tube (joined H s) (3*η)) from congrArg ENNReal.toReal (measure_shift _ _)]
    have hf₀ : 0 ≤ faceCost H s := Finset.sum_nonneg fun _ _ => vol_nonneg _
    have hb₀ : 0 ≤ boxCost H s := by unfold boxCost; positivity
    linarith only [motion_le_faceCost hs hpos a,ht',
      mul_nonneg (borderCost_pos n).le hf₀,mul_nonneg hη.le hb₀]
  exact (Finset.sum_le_sum fun a _ => hb a).trans_eq (by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,copyExcessCost,mul_assoc])

end DrumProof.Grid.Frequency
