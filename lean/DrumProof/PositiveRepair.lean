-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.DefectProjection
public import DrumProof.SmallDefect
public import DrumProof.RankDifference
import Mathlib.Tactic

@[expose] public noncomputable section
set_option autoImplicit false

namespace DrumProof.Barrier
open Module
open scoped InnerProductSpace

/-- Repair the negative part of B by a projection of rank at most the rank of A - B. -/
theorem positive_repair {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (A B R : H →ₗ[ℝ] H)
    [FiniteDimensional ℝ (LinearMap.range (A-B))]
    (ha : ∀ v, 0 ≤ ⟪A v,v⟫_ℝ) (hs : B.IsSymmetric)
    (hr : ∀ v, 0 ≤ ⟪R v,v⟫_ℝ) (hn : ∀ v, ‖R v‖ ≤ ‖v‖)
    {δ : ℝ} (hd : 0 < δ) (he : ∀ v, ‖B v - R v‖ ≤ δ * ‖v‖) :
    ∃ D : H →ₗ[ℝ] H, D.IsSymmetric ∧
      (∀ x, 0 ≤ ⟪D x,x⟫_ℝ ∧ ⟪D x,x⟫_ℝ ≤ (1+3*δ)*‖x‖^2) ∧
      (∀ x, ‖D x-R x‖ ≤ 3*δ*‖x‖) ∧
      (∀ x, ‖D x-B x‖ ≤ 2*δ*‖x‖) ∧
      FiniteDimensional ℝ (LinearMap.range (D-B)) ∧
      finrank ℝ (LinearMap.range (D-B)) ≤ finrank ℝ (LinearMap.range (A-B)) := by
  have hl (x : H) : -δ*‖x‖^2 ≤ ⟪B x,x⟫_ℝ := by
    have h := (abs_le.mp ((abs_real_inner_le_norm (B x - R x) x).trans
      (mul_le_mul_of_nonneg_right (he x) (norm_nonneg x)))).1
    rw [inner_sub_left] at h
    linarith only [h,hr x]
  obtain ⟨U,hU,hRank,hPos⟩ := repair_projection A B ha hs hd hl
  let D := B + (2*δ) • U.starProjection.toLinearMap
  have hB (x : H) : ‖D x-B x‖ ≤ 2*δ*‖x‖ := by
    unfold D
    rw [LinearMap.add_apply,add_sub_cancel_left,LinearMap.smul_apply,
      norm_smul,Real.norm_eq_abs,abs_of_pos (show 0 < 2*δ by positivity)]
    exact mul_le_mul_of_nonneg_left (wall_projection_norm U x) (by positivity)
  have hR (x : H) : ‖D x-R x‖ ≤ 3*δ*‖x‖ := by
    rw [← sub_add_sub_cancel (D x) (B x) (R x)]
    exact (norm_add_le _ _).trans (by linarith only [hB x,he x])
  obtain ⟨hf,hrk⟩ := rank_shift B U (2*δ)
  refine ⟨D,?_,fun x => ⟨hPos x,small_defect_inner hd hn hR x (hPos x)⟩,
    hR,hB,hf,hrk.trans hRank⟩
  intro x y
  simp only [D,LinearMap.add_apply,LinearMap.smul_apply,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right,hs x y,wall_projection_symm U x y]

end DrumProof.Barrier
