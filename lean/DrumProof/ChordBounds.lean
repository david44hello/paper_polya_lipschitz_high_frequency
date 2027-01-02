-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.BallConditions
public import DrumProof.AffinePath
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set

set_option autoImplicit false

variable {d : ℕ} {F : Set (E d)} {e : E d} {u : E d → ℝ} {C l s t δ : ℝ}

private theorem section_pd_eq (f : Frame e) (hu : u ∈ testFunctions F)
    (t : ℝ) (y : E (d-1)) (i : Fin (d-1)) :
    pd i (sectionFn f u t) y =
      fderiv ℝ u (f.point (t,y)) (f.trans (EuclideanSpace.single i 1)) := by
  have hg : HasFDerivAt (fun z => f.point (t,z)) f.trans.toContinuousLinearMap y :=
    f.trans.toContinuousLinearMap.hasFDerivAt.const_add (t • e)
  have h := (hu.1.differentiable (by simp) (f.point (t,y))).hasFDerivAt.comp y hg
  exact DFunLike.congr_fun h.fderiv (EuclideanSpace.single i 1)

private theorem unit_apply_le (A : E d →L[ℝ] ℝ) {v : E d} (hv : ‖v‖ = 1) :
    |A v| ≤ ‖A‖ := by
  simpa only [Real.norm_eq_abs, hv, mul_one] using A.le_opNorm v

theorem section_bounds (f : Frame e) (he : ‖e‖ = 1) (hu : u ∈ testFunctions F)
    (hh : ∀ x y : E d, |u x| ≤ C ∧ ‖fderiv ℝ u x‖ ≤ C ∧
      |u x - u y| ≤ C * dist x y ∧ ‖fderiv ℝ u x - fderiv ℝ u y‖ ≤ C * dist x y)
    (t : ℝ) (y : E (d-1)) :
    |sectionFn f u t y| ≤ C ∧ |sectionFn f (along e u) t y| ≤ C ∧
      ∀ i, |pd i (sectionFn f u t) y| ≤ C := by
  obtain ⟨hv,hd,_⟩ := hh (f.point (t,y)) (f.point (t,y))
  refine ⟨hv, (unit_apply_le _ he).trans hd, fun i => ?_⟩
  rw [section_pd_eq f hu]
  exact (unit_apply_le _ (v := f.trans (EuclideanSpace.single i 1)) (by simp)).trans hd

private theorem chord_abs_le (hl : l < s) (ht : t ∈ Icc l s) {x y z B : ℝ}
    (hx : |x - z| ≤ B) (hy : |y - z| ≤ B) :
    |(s-t)/(s-l) * x + (t-l)/(s-l) * y - z| ≤ B := by
  let a := (s-t)/(s-l)
  let b := (t-l)/(s-l)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr ht.2) (sub_pos.mpr hl).le
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr ht.1) (sub_pos.mpr hl).le
  have hab : a + b = 1 := by
    unfold a b
    rw [← add_div, sub_add_sub_cancel, div_self (sub_pos.mpr hl).ne']
  calc
    |a*x + b*y - z| = |a*(x-z) + b*(y-z)| := by
      rw [mul_sub, mul_sub, ← add_sub_add_comm, ← add_mul, hab, one_mul]
    _ ≤ |a*(x-z)| + |b*(y-z)| := abs_add_le _ _
    _ ≤ a*B + b*B := by
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      exact add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = B := by rw [← add_mul, hab, one_mul]

theorem chord_bounds (f : Frame e) (he : ‖e‖ = 1) (hu : u ∈ testFunctions F)
    (hc : 0 ≤ C)
    (hh : ∀ x y : E d, |u x| ≤ C ∧ ‖fderiv ℝ u x‖ ≤ C ∧
      |u x - u y| ≤ C * dist x y ∧ ‖fderiv ℝ u x - fderiv ℝ u y‖ ≤ C * dist x y)
    (hl : l < s) (ht : t ∈ Set.Icc l s) (hd : s-l ≤ δ) (y : E (d-1)) :
    |pathValue f u l s t y - sectionFn f u t y| ≤ C*δ ∧
      ∀ i, |pd i (pathValue f u l s t - sectionFn f u t) y| ≤ C*δ := by
  have bound (r : ℝ) (hr : r ∈ Icc l s) :
      |sectionFn f u r y - sectionFn f u t y| ≤ C*δ ∧
      ∀ i, |pd i (sectionFn f u r) y - pd i (sectionFn f u t) y| ≤ C*δ := by
    have hdist : dist (f.point (r,y)) (f.point (t,y)) ≤ δ := by
      change dist (r • e + f.trans y) (t • e + f.trans y) ≤ δ
      rw [dist_add_right, dist_eq_norm, ← sub_smul, norm_smul, he, mul_one, Real.norm_eq_abs]
      exact abs_sub_le_iff.mpr ⟨(sub_le_sub hr.2 ht.1).trans hd, (sub_le_sub ht.2 hr.1).trans hd⟩
    have hm := mul_le_mul_of_nonneg_left hdist hc
    obtain ⟨_,_,hv,hD⟩ := hh (f.point (r,y)) (f.point (t,y))
    refine ⟨hv.trans hm, fun i => ?_⟩
    rw [section_pd_eq f hu, section_pd_eq f hu]
    exact (unit_apply_le (fderiv ℝ u (f.point (r,y)) - fderiv ℝ u (f.point (t,y)))
      (v := f.trans (EuclideanSpace.single i 1)) (by simp)).trans (hD.trans hm)
  have h₁ := bound l ⟨le_rfl, hl.le⟩
  have h₂ := bound s ⟨hl.le, le_rfl⟩
  refine ⟨chord_abs_le hl ht h₁.1 h₂.1, fun i => ?_⟩
  have h (r : ℝ) : DifferentiableAt ℝ (sectionFn f u r) y :=
    (section_univ f hu r).1.differentiable (by simp) y
  have hp := (path_test f hu l s t).1.differentiable (by simp) y
  rw [pd, fderiv_sub hp (h t), pathValue, interpolate,
    fderiv_add ((h l).const_smul _) ((h s).const_smul _),
    fderiv_const_smul (h l), fderiv_const_smul (h s)]
  exact chord_abs_le hl ht (h₁.2 i) (h₂.2 i)

end DrumProof.Grid.Frequency
