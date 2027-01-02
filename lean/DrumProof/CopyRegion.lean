-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.CopyExcess
public import DrumProof.CopyMargin
public import DrumProof.CopyTube
public import DrumProof.CopyBounds
public import DrumProof.OuterWalls
public import DrumProof.JoinedEnds
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

open Barrier Module
variable {n : ℕ} {H η t : ℝ} {k : ℤ} {s : Finset (Row n)}

theorem left_outer (hH : 0 < H) (hs : separatedRows s) (hk : ∀ p ∈ s, p.1 0 = k) :
    OuterBound (firstAxis n) (leftWalls H s) :=
  leftWalls_outerBound fun _ _ hp _ hq hne => leftEndpoints_separated hH hs hk hp hq hne

def copyTubeCost (n : ℕ) := (5 * (Fintype.card (Offset n) : ℝ) + 1) * borderCost n

theorem copyTubeCost_pos (n : ℕ) : 0 < copyTubeCost n :=
  mul_pos (by positivity) (borderCost_pos n)

theorem copy_tubes (hH : 10 ≤ H) (hη : 0 < η) (hη' : η < 1) (hs : separatedRows s) :
    volume (tube (joined H s) 1) ≠ ⊤ ∧ volume (tube (copied H η s) 1) ≠ ⊤ ∧
    vol (tube (joined H s) 1) ≤ copyTubeCost n * (boxCost H s + faceCost H s) ∧
    vol (tube (copied H η s) 1) ≤ copyTubeCost n * (boxCost H s + faceCost H s) := by
  obtain ⟨hf,hb⟩ := joined_tube hs (by norm_num : (0:ℝ)<1) (by linarith : 1 ≤ H)
  obtain ⟨hf',hb'⟩ := joined_tube hs (by norm_num : (0:ℝ)<5) (by linarith : 5 ≤ H)
  obtain ⟨hu,hv⟩ := shift_union_volume hf' (copied_tube_subset hη hη' (copied_open H η s)
    (shift_joined_subset_copied hH hη hη' hs) (copied_subset_iUnion_shift_thickening hH hη hη' hs))
  have h₁ : 0 ≤ faceCost H s := Finset.sum_nonneg fun _ _ => vol_nonneg _
  have hh : 0 < H := by linarith
  have h₂ : 0 ≤ boxCost H s := by unfold boxCost; positivity
  have h₃ := borderCost_pos n
  refine ⟨hf,hu,?_,?_⟩
  · rw [one_mul] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left h₃.le
      (le_add_of_nonneg_left (by positivity))) (add_nonneg h₂ h₁))
  refine hv.trans ((mul_le_mul_of_nonneg_left hb' (Nat.cast_nonneg _)).trans ?_)
  unfold copyTubeCost
  linarith only [mul_nonneg h₃.le (add_nonneg h₂ h₁),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card (Offset n))) (mul_nonneg h₃.le h₁)]

theorem copy_volumes (hH : 10 ≤ H) (hη : 0 < η) (hη' : η < 1) (hs : separatedRows s) :
    volume (copied H η s) ≠ ⊤ ∧
    vol (copied H η s \ joined H s) ≤ copyExcessCost n * (η * boxCost H s + faceCost H s) ∧
    vol (copied H η s) = vol (baseRegion H s) + vol (copied H η s \ joined H s) := by
  have hh : 0 < H := by linarith
  have hi := (self_subset_thickening hη _).trans (copied_margin hη hη' hH hs)
  have hk : volume (joined H s) ≠ ⊤ := (joined_bounded hs hh).measure_lt_top.ne
  obtain ⟨hf,hv⟩ := copy_excess hs hH hη hη' (copied_subset_iUnion_shift_thickening hH hη hη' hs)
  have hd : volume (copied H η s) ≠ ⊤ := by
    exact measure_ne_top_of_subset (show copied H η s ⊆ joined H s ∪ (copied H η s \ joined H s)
      from fun x hx => by by_cases hm : x ∈ joined H s <;> simp [hm,hx]) (measure_union_ne_top hk hf)
  refine ⟨hd,hv,?_⟩
  have he : vol (joined H s) = vol (baseRegion H s) :=
    congrArg ENNReal.toReal (measure_congr (joined_ae_baseRegion hs hh))
  rw [← he]
  change volume.real (copied H η s) = volume.real (joined H s) +
    volume.real (copied H η s \ joined H s)
  rw [measureReal_sdiff hi joined_open.measurableSet hd]
  ring

end DrumProof.Grid.Frequency
