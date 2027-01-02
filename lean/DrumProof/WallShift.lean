-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.ExtensionEnergy
import Mathlib.Tactic

@[expose] public noncomputable section
set_option autoImplicit false

namespace DrumProof.Barrier
open Module
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (X : Submodule ℝ H) [FiniteDimensional ℝ X]

theorem wall_projection_symm : X.starProjection.toLinearMap.IsSymmetric :=
  X.starProjection_isSymmetric

theorem wall_projection_value (x : H) :
    ⟪X.starProjection.toLinearMap x,x⟫_ℝ = ‖X.starProjection x‖^2 :=
  X.re_inner_starProjection_eq_normSq x

theorem wall_projection_norm (x : H) : ‖X.starProjection.toLinearMap x‖ ≤ ‖x‖ :=
  X.norm_starProjection_apply_le x

theorem wall_projection_bounds (x : H) :
    0 ≤ ⟪X.starProjection.toLinearMap x,x⟫_ℝ ∧
    ⟪X.starProjection.toLinearMap x,x⟫_ℝ ≤ ‖x‖^2 := by
  rw [wall_projection_value]
  exact ⟨sq_nonneg _,pow_le_pow_left₀ (norm_nonneg _) (wall_projection_norm X x) 2⟩

theorem wall_projection_range : LinearMap.range X.starProjection.toLinearMap = X :=
  X.range_starProjection

theorem wall_projection_rank :
    FiniteDimensional ℝ (LinearMap.range X.starProjection.toLinearMap) ∧
    finrank ℝ (LinearMap.range X.starProjection.toLinearMap) ≤ finrank ℝ X := by
  rw [wall_projection_range]
  exact ⟨inferInstance,le_rfl⟩

/-- The increase of the linear coefficient pays for the mixed term and the
wall penalty, without requiring B to preserve X. -/
theorem wall_shift {B : H →ₗ[ℝ] H} (hb : B.IsSymmetric)
    (hB : ∀ x, 0 ≤ ⟪B x,x⟫_ℝ ∧ ⟪B x,x⟫_ℝ ≤ 2*‖x‖^2)
    {α r δ : ℝ} (hα : 0 < α) (hr : 0 ≤ r) (hsmall : 4*r ≤ α^2)
    (hδ : δ ≤ α*r) (x : H) :
    ‖B x‖^2 + α*⟪B x,x⟫_ℝ + δ*‖X.starProjection x‖^2 ≤
      ‖(B + r • X.starProjection.toLinearMap) x‖^2 +
        (2*α)*⟪(B + r • X.starProjection.toLinearMap) x,x⟫_ℝ := by
  have hnorm := norm_control hb (fun y => (hB y).1) zero_lt_two (fun y => (hB y).2) x
  have hp := sq_nonneg ‖X.starProjection x‖
  have hmix : -(α*⟪B x,x⟫_ℝ) - α*r*‖X.starProjection x‖^2 ≤
      2*r*⟪B x,X.starProjection x⟫_ℝ := by
    have hy := sq_nonneg ‖α • B x + (2*r) • X.starProjection x‖
    simp only [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,
      norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at hy
    apply le_of_mul_le_mul_left _ hα
    have hr' : 2*r ≤ α^2 := by linarith only [hr,hsmall]
    linarith only [hy,mul_le_mul_of_nonneg_left hnorm (sq_nonneg α),
      mul_le_mul_of_nonneg_right hr' (mul_nonneg hr hp)]
  simp only [LinearMap.add_apply,LinearMap.smul_apply,norm_add_sq_real,
    real_inner_smul_right,inner_add_left,real_inner_smul_left,wall_projection_value]
  simp only [ContinuousLinearMap.coe_coe]
  linarith only [hmix,mul_le_mul_of_nonneg_right hδ hp,sq_nonneg ‖r • X.starProjection x‖]

end DrumProof.Barrier
