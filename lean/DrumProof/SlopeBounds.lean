-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.BallConditions
public import DrumProof.AffinePath
import Mathlib.Tactic

set_option autoImplicit false

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set Metric

variable {d : ℕ} {F : Set (E d)} {e : E d} {u : E d → ℝ} {C l s t δ : ℝ}

private theorem axial_dist_le (f : Frame e) (he : ‖e‖ = 1) {a b : ℝ}
    (ha : a ∈ Icc l s) (hb : b ∈ Icc l s) (hd : s-l ≤ δ) (y : E (d-1)) :
    dist (f.point (a,y)) (f.point (b,y)) ≤ δ := by
  change dist (a • e + f.trans y) (b • e + f.trans y) ≤ δ
  rw [dist_add_right, dist_eq_norm, ← sub_smul, norm_smul, he, mul_one, Real.norm_eq_abs,
    abs_sub_le_iff]
  exact ⟨(sub_le_sub ha.2 hb.1).trans hd, (sub_le_sub hb.2 ha.1).trans hd⟩

theorem slope_bounds (f : Frame e) (he : ‖e‖ = 1) (hu : u ∈ testFunctions F) (hc : 0 ≤ C)
    (hh : ∀ x y : E d, |u x| ≤ C ∧ ‖fderiv ℝ u x‖ ≤ C ∧ |u x - u y| ≤ C*dist x y ∧
      ‖fderiv ℝ u x - fderiv ℝ u y‖ ≤ C*dist x y)
    (hl : l < s) (ht : t ∈ Icc l s) (hd : s-l ≤ δ) (y : E (d-1)) :
    |pathSlope f u l s y - sectionFn f (along e u) t y| ≤ C*δ := by
  obtain ⟨r, hr, h⟩ := exists_hasDerivAt_eq_slope (fun a => sectionFn f u a y)
    (fun a => sectionFn f (along e u) a y) hl
    (fun a _ => (along_deriv f hu a y).continuousAt.continuousWithinAt)
    (fun a _ => along_deriv f hu a y)
  have hs : pathSlope f u l s y = sectionFn f (along e u) r y := by
    simpa only [pathSlope, slopeVec, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      div_eq_inv_mul] using h.symm
  rw [hs, ← Real.norm_eq_abs]
  let D := fderiv ℝ u (f.point (r,y)) - fderiv ℝ u (f.point (t,y))
  change ‖D e‖ ≤ C*δ
  refine (D.le_opNorm e).trans ?_
  rw [he, mul_one]
  exact (hh (f.point (r,y)) (f.point (t,y))).2.2.2.trans
    (mul_le_mul_of_nonneg_left (axial_dist_le f he (Ioo_subset_Icc_self hr) ht hd y) hc)

theorem cross_chord (f : Frame e) (he : ‖e‖ = 1) (hc : 0 ≤ C)
    (hh : ∀ x y : E d, |u x - u y| ≤ C*dist x y)
    (hl : l < s) (ht : t ∈ Icc l s) {z : ℝ} (hz : z ∈ Icc l s) (hd : s-l ≤ δ)
    (y : E (d-1)) :
    |pathValue f u l s t y - sectionFn f u z y| ≤ C*δ := by
  have hb (a : ℝ) (ha : a ∈ Icc l s) :
      sectionFn f u a y ∈ closedBall (sectionFn f u z y) (C*δ) := by
    rw [mem_closedBall, Real.dist_eq]
    exact (hh (f.point (a,y)) (f.point (z,y))).trans
      (mul_le_mul_of_nonneg_left (axial_dist_le f he ha hz hd y) hc)
  rw [← Real.dist_eq, ← mem_closedBall]
  simp only [pathValue, interpolate, Pi.add_apply, Pi.smul_apply]
  have hp := sub_pos.mpr hl
  refine convex_closedBall _ _ (hb l (left_mem_Icc.mpr hl.le)) (hb s (right_mem_Icc.mpr hl.le))
    (div_nonneg (sub_nonneg.mpr ht.2) hp.le) (div_nonneg (sub_nonneg.mpr ht.1) hp.le) ?_
  rw [← add_div, sub_add_sub_cancel, div_self hp.ne']

end DrumProof.Grid.Frequency
