-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.StripRepresentative
public import DrumProof.StripExtension
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

open Module Barrier

variable {n : ℕ} {s : Finset (Row n)} {H η l c C t : ℝ} {k : ℤ}

theorem strip_control {D : Set (E (n+1))} {hD : MeasurableSet D}
    (v : sectionSpace hD) {a : ℝ} (q : AxialMode H s v.val a)
    (hH : 0 < H) (hl : 0 < l) (hl' : l ≤ 1) :
    ‖sectionRestrict hD (rowStrip_measurable H l s) v‖^2 ≤
      2*l*endMass q + 2*l^2*stripSquare H l s q.g := by
  refine (rowStrip_restrict_sq_le hD v hH s l).trans ?_
  refine (strip_square_congr q.rep H l s).symm.trans_le ?_
  refine strip_extension hH hl ((memLp_congr_ae q.rep).mpr (Lp.memLp v.val))
    q.finite q.um q.gm ?_ q.derivative q.wall
  filter_upwards [q.absolute] with z hz
  intro p hp hzp
  refine (hz p hp hzp).mono ?_
  rw [uIcc_of_le (le_add_of_nonneg_right hl.le),uIcc_of_le (le_add_of_nonneg_right zero_le_one)]
  exact Icc_subset_Icc_right (add_le_add le_rfl hl')

def stripSize (n : ℕ) (C : ℝ) := min (1/8) (vol (unitCore (n+1))/(8*C))
def stripGain (n : ℕ) (C : ℝ) := vol (unitCore (n+1))*stripSize n C/8

theorem stripSize_pos (n : ℕ) (hc : 0 < C) : 0 < stripSize n C :=
  lt_min (by norm_num) (div_pos (vol_unitCore_pos _) (by positivity))

theorem stripGain_pos (n : ℕ) (hc : 0 < C) : 0 < stripGain n C :=
  div_pos (mul_pos (vol_unitCore_pos _) (stripSize_pos n hc)) (by norm_num)

/-- The missing occupation argument on the strips of the actual row
family. The mode hypotheses include the local axial energy bound. -/
theorem strip_deficit (hη : 0 < η) (hη' : η < 1) (hH : 10 ≤ H)
    (hs : separatedRows s) (hk : ∀ p ∈ s, p.1 0 = k) (hc : 0 < C)
    (w : RowModes H η s C t)
    (q : ∀ i, AxialMode H s (w.e i).val (w.v i))
    (hg : (∑ i, stripSquare H (stripSize n C) s (q i).g) ≤ C*boxCost H s) :
    first w.v ≤ firstBulk (n+1) * vol (copied H η s) - stripGain n C * boxCost H s := by
  let l := stripSize n C
  have hl : 0 < l := stripSize_pos n hc
  have hl' : l ≤ 1/4 := (min_le_left _ _).trans (by norm_num)
  have hl₁ : l ≤ 1 := by linarith
  have h₀ : 0 < H := by linarith
  have h₁ : 2*C*l ≤ vol (unitCore (n+1))/4 := by
    have h₂ : l ≤ vol (unitCore (n+1))/(8*C) := min_le_right _ _
    linarith only [(le_div_iff₀ (by positivity)).mp h₂]
  refine first_deficit (copied_open H η s).measurableSet (copy_volumes hH hη hη' hs).1
    (rowStrip_measurable H l s) (rowStrip_subset_copied hη hη' hH hs hl₁)
    w.e w.ortho w.v (fun i => endMass (q i)) w.upper
    (fun i => integral_nonneg fun _ => sq_nonneg _) (fun i => (q i).energy)
    (fun i => (q i).bound) (by unfold boxCost; positivity) hl hl'
    (rowStrip_vol h₀ hs hk hl hl₁) h₁ ?_
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    strip_control (w.e i) (q i) h₀ hl hl₁
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at hsum
  apply hsum.trans
  apply add_le_add le_rfl
  exact (mul_le_mul_of_nonneg_left hg (show 0 ≤ 2*l^2 by positivity)).trans_eq (by ring)

end DrumProof.Grid.Frequency
