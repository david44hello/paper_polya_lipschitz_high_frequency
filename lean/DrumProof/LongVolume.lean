-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.CoverReduction
public import DrumProof.SlabVolume
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

set_option autoImplicit false

variable {d : ℕ} {F : Set (E d)} {e : E d} {H α R x : ℝ}

/-- The excess volume of the long rows is bounded by the discrepancy. -/
theorem long_volume (ho : Drum F) (hb : Bornology.IsBounded F) (he : ‖e‖ = 1)
    (f : Frame e) (hH : 0 < H) (ha : 0 < α) (ha' : α ≤ 1/2) :
    volume.real (longPart F f H α) ≤ vol F + discrepancy F f H α := by
  have hv : volume (f.point ⁻¹' F) = volume F :=
    (f.measure_preserving he).measure_preimage ho.1.measurableSet.nullMeasurableSet
  have ht := measureReal_symmDiff_le ⊥ (long_finite ho he f hH ha ha')
    (hv.trans_ne hb.measure_lt_top.ne)
  rw [symmDiff_comm (longPart F f H α) (f.point ⁻¹' F), add_comm] at ht
  simpa only [symmDiff_bot, discrepancy, vol, Measure.real, hv] using ht

/-- Every nonempty section lies strictly between the axial bounds of the ball. -/
theorem section_inside (f : Frame e) (hR : F ⊆ ball 0 R) (he : ‖e‖ = 1)
    (hx : (sectionAt F f x).Nonempty) : -R < x ∧ x < R := by
  obtain ⟨y,hy⟩ := hx
  have h := abs_real_inner_le_norm (x • e + f.trans y) e
  rw [inner_add_left, real_inner_smul_left, f.orthogonal, real_inner_self_eq_norm_sq,
    he, one_pow, mul_one, add_zero, mul_one] at h
  have hl : ‖x • e + f.trans y‖ < R := by
    simpa [Metric.mem_ball, Frame.point] using hR (show f.point (x,y) ∈ F from hy)
  exact abs_lt.mp (h.trans_lt hl)

end DrumProof.Grid.Frequency
