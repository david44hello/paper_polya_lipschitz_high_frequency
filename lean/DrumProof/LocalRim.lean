-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.LocalWindow
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

namespace Local

variable {m : ℕ}

private theorem cut_cut (x : E m) (r s : ℝ) (u : RealSpace m) :
    cut x r (cut x s u) = cut x (min r s) u := by
  unfold cut
  apply Lp.ext
  have hb (t : ℝ) : MeasurableSet (ball x t) := measurableSet_ball
  filter_upwards [mask_ae (hb r) (mask (hb s) u),mask_ae (hb s) u,
    mask_ae (hb (min r s)) u] with y hr hs h
  rw [hr,h]
  have hm : y ∈ ball x (min r s) ↔ y ∈ ball x r ∧ y ∈ ball x s := by
    simp only [mem_ball,lt_min_iff]
  by_cases h₁ : y ∈ ball x r <;> by_cases h₂ : y ∈ ball x s <;> simp [hm,h₁,h₂,hs]

private theorem cut_residual_sq (x : E m) (r : ℝ) (u : RealSpace m) :
    ‖u - cut x r u‖^2 = ‖u‖^2 - ‖cut x r u‖^2 := by
  have hb : MeasurableSet (ball x r) := measurableSet_ball
  rw [cut,mask_sub,← (fourierEmbedding m).norm_map (mask hb.compl u),← residual_real hb u,
    residual_sq,(fourierEmbedding m).norm_map,← section_real hb u]
  rfl

/-- Only the part of the input within distance a of the window boundary
contributes to the commutator of a range-a operator with the window. -/
theorem rim {A : Operator m} {a R : ℝ} (ha : 0 < a) (hA : Range A a) (hR : 2*a < R)
    (u : RealSpace m) (x : E m) :
    cost A R u x ≤ 4*‖A‖^2 * (‖cut x (R+a) u‖^2 - ‖cut x (R-a) u‖^2) := by
  have hi : R-a ≤ R := sub_le_self _ ha.le
  have ho : R ≤ R+a := le_add_of_nonneg_right ha.le
  have houter := (hA u x R (by linarith)).1
  have hinner := (hA u x (R-a) (by linarith)).2
  rw [sub_add_cancel] at hinner
  let v := cut x (R+a) u - cut x (R-a) u
  have hv : ‖v‖^2 = ‖cut x (R+a) u‖^2 - ‖cut x (R-a) u‖^2 := by
    have h := cut_residual_sq x (R-a) (cut x (R+a) u)
    rwa [cut_cut,min_eq_left (hi.trans ho)] at h
  have hc (w : RealSpace m) : ‖cut x R w‖ ≤ ‖w‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [← sub_nonneg,← cut_residual_sq]
    exact sq_nonneg _
  calc
    cost A R u x = ‖A (cut x R v) - cut x R (A v)‖^2 := by
      simp only [cost,v,map_sub,cut_cut,min_eq_left ho,min_eq_right hi,houter,hinner]
      rw [sub_sub_sub_cancel_right]
    _ ≤ (‖A‖ * ‖v‖ + ‖A‖ * ‖v‖)^2 := by
      apply pow_le_pow_left₀ (norm_nonneg _)
      exact (norm_sub_le _ _).trans (add_le_add
        ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hc v) (norm_nonneg A)))
        ((hc (A v)).trans (A.le_opNorm _)))
    _ = 4*‖A‖^2 * (‖cut x (R+a) u‖^2 - ‖cut x (R-a) u‖^2) := by rw [← hv]; ring

end Local

end DrumProof.Grid.Frequency
