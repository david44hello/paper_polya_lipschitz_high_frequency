-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.BaseMotion
public import DrumProof.RowSpectrum
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace Topology symmDiff

variable {n : ℕ} {H η : ℝ} {s : Finset (Row n)}

def lateralCost (n : ℕ) : ℝ := Fintype.card (Offset n) + (2:ℝ)

theorem lateralCost_pos (n : ℕ) : 0 < lateralCost n := by
  unfold lateralCost
  positivity

/-- Compare transverse translations with those of the original union.
There is no term proportional to the number of original ends. -/
theorem copy_motion (hH : 10 ≤ H) (hη : 0 < η) (hη' : η < 1) (hs : separatedRows s) :
    transverse (copied H η s) (firstAxis n) 1 ≤
      lateralCost n * (faceCost H s + rowsExtra H η s) := by
  have h₀ : 0 < H := by linarith
  have hf := baseRegion_finite hs h₀
  obtain ⟨hd,_,hv⟩ := copy_volumes hH hη hη' hs
  have hsub : baseRegion H s ⊆ copied H η s :=
    (baseRegion_subset_joined hs).trans
      ((self_subset_thickening hη _).trans (copied_margin hη hη' hH hs))
  have hdif : vol (copied H η s ∆ baseRegion H s) = rowsExtra H η s := by
    have he : copied H η s ∆ baseRegion H s = copied H η s \ baseRegion H s := by
      rw [symmDiff_def,sdiff_eq_empty.mpr hsub,union_empty]
    rw [he]
    change volume.real (copied H η s \ baseRegion H s) = _
    rw [measureReal_sdiff hsub (baseRegion_open hs).measurableSet hd]
    change vol (copied H η s) - vol (baseRegion H s) = _
    rw [hv,add_sub_cancel_left]
    rfl
  have hb : transverse (baseRegion H s) (firstAxis n) 1 ≤
      Fintype.card (Offset n) * faceCost H s := by
    refine csSup_le ⟨_,0,by simp,by simp,rfl⟩ ?_
    rintro _ ⟨q,hq,hn,rfl⟩
    exact base_motion hH hs hq hn
  have ht := transverse_mono_transfer hd hf (firstAxis n) zero_le_one le_rfl
  rw [hdif] at ht
  have hy : 0 ≤ faceCost H s := Finset.sum_nonneg fun _ _ => vol_nonneg _
  have hx : 0 ≤ rowsExtra H η s := vol_nonneg _
  unfold lateralCost
  linarith only [ht,hb,hy,mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card (Offset n))) hx]

end DrumProof.Grid.Frequency
