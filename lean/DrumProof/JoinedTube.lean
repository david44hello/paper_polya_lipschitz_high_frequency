-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.NearCell
public import DrumProof.TubeBuffer
public import DrumProof.RowMotion
public import DrumProof.RowRims
public import DrumProof.JoinedCore
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

variable {n : ℕ} {H r : ℝ} {s : Finset (Row n)}

def borderSet (H : ℝ) (s : Finset (Row n)) (r : ℝ) (a : Offset n) :=
  (baseRegion H s ∆ shift (baseRegion H s) (motion H a)) ∪ shift (rims H s r) (motion H a)

theorem border_set (hs : separatedRows s) (hr : 0 < r) (hrH : r ≤ H) {v : E (n+1)}
    (hv : v ∈ clearPoints H n) (ht : v ∈ tube (joined H s) r) :
    ∃ a, v ∈ borderSet H s r a := by
  have hh := hr.trans_le hrH
  obtain ⟨⟨p,hp,hdp⟩,⟨q,hq,hdq⟩⟩ := near_opposite (joined_subset_closure_baseRegion hh) ht
  have hp' : p ∈ clearPoints H n := by
    obtain ⟨b,_,⟨x,z⟩,⟨_,hz⟩,rfl⟩ := mem_iUnion₂.mp hp
    exact ⟨x,z,rfl,_,hz⟩
  have h : ∃ w ∈ clearPoints H n, dist v w < r ∧
      ((v ∈ baseRegion H s ∧ w ∉ baseRegion H s) ∨
        (w ∈ baseRegion H s ∧ v ∉ baseRegion H s)) := by
    by_cases hh : v ∈ baseRegion H s
    · obtain ⟨x,z,he,hz,hn⟩ := hq
      exact ⟨q,⟨x,z,he,hz⟩,hdq,Or.inl ⟨hh,hn⟩⟩
    exact ⟨p,hp',hdp,Or.inr ⟨hp,hh⟩⟩
  obtain ⟨w,⟨y,u,rfl,hu⟩,hd,hne⟩ := h
  obtain ⟨x,z,rfl,hz⟩ := hv
  obtain ⟨hxy,a,z',ha,he⟩ := near_cell (n := n) hr hrH hz hu hd
  refine ⟨a,?_⟩
  rw [borderSet,symmDiff_def,shift_preimage,shift_preimage]
  simp only [Set.mem_union,Set.mem_sdiff,Set.mem_preimage,← sub_eq_add_neg]
  rw [ha]
  have ho := he s
  by_cases h₁ : (firstFrame n).point (x,z') ∈ baseRegion H s
  · rcases hne with ⟨_,hn⟩|⟨_,hn⟩
    · exact Or.inr (rim_near hs hxy (Or.inl ⟨h₁,mt ho.mp hn⟩))
    exact Or.inl (Or.inr ⟨h₁,hn⟩)
  rcases hne with ⟨hin,_⟩|⟨hin,_⟩
  · exact Or.inl (Or.inl ⟨hin,h₁⟩)
  exact Or.inr (rim_near hs hxy (Or.inr ⟨ho.mpr hin,h₁⟩))

def borderCost (n : ℕ) := (Fintype.card (Offset n) : ℝ) * 4

theorem borderCost_pos (n : ℕ) : 0 < borderCost n := by
  unfold borderCost
  positivity

/-- The neighborhood of an internal join is charged only when a
neighbor changes or an original interval has an endpoint nearby. -/
theorem joined_tube (hs : separatedRows s) (hr : 0 < r) (hrH : r ≤ H) :
    volume (tube (joined H s) r) ≠ ⊤ ∧
    vol (tube (joined H s) r) ≤ borderCost n * (r * boxCost H s + faceCost H s) := by
  let B := borderSet H s r
  have hu : volume (tube (joined H s) r) ≤ volume (⋃ a, B a) := by
    apply measure_mono_ae
    filter_upwards [clearPoints_ae n (hr.trans_le hrH)] with v hv
    exact fun ht => mem_iUnion.mpr (border_set hs hr hrH hv ht)
  have hf (a : Offset n) : volume (B a) ≠ ⊤ :=
    measure_union_ne_top (motion_symmDiff_finite hs (hr.trans_le hrH) a)
      (shift_finite (rims_finite H s r) _)
  have hfin := (measure_iUnion_fintype_le volume B).trans_lt
    (ENNReal.sum_lt_top.mpr (fun a _ => (hf a).lt_top))
  refine ⟨(hu.trans_lt hfin).ne,?_⟩
  apply (ENNReal.toReal_mono hfin.ne hu).trans
  apply (ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr (fun a _ => hf a))
    (measure_iUnion_fintype_le volume B)).trans
  rw [ENNReal.toReal_sum (fun a _ => hf a)]
  have hb (a) : (volume (B a)).toReal ≤ 4*(r*boxCost H s + faceCost H s) := by
    have h₁ := motion_le_faceCost hs (hr.trans_le hrH) a
    have h₂ := rims_vol_le s (hr.trans_le hrH) hr
    have h₃ : 0 ≤ faceCost H s := Finset.sum_nonneg fun _ _ => vol_nonneg _
    apply (measureReal_union_le _ _).trans
    change vol (_ ∆ _) + vol (shift (rims H s r) (motion H a)) ≤ _
    rw [show vol (shift (rims H s r) (motion H a)) = vol (rims H s r) from
      congrArg ENNReal.toReal (measure_shift _ _)]
    linarith only [h₁,h₂,h₃]
  exact (Finset.sum_le_sum fun a _ => hb a).trans_eq (by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,borderCost,mul_assoc])

end DrumProof.Grid.Frequency
