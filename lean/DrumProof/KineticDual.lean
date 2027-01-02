-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.BallConditions
public import DrumProof.QuadraticCoordinates
public import DrumProof.KineticTrace
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Phase.Channel
open scoped InnerProductSpace

set_option autoImplicit false

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (U : Submodule ℝ Y) [FiniteDimensional ℝ U] (C : Y →ₗ[ℝ] Y) (J : U →ₗ[ℝ] U)

private theorem kinetic_lower (hu : ∀ y, ⟪C y,y⟫_ℝ ≤ 1/2 * ‖y‖^2) (v : U) :
    1/2 * ‖v‖^2 ≤ ⟪v - compression U C v,v⟫_ℝ := by
  rw [inner_sub_left, real_inner_self_eq_norm_sq, compression_pair]
  have hv : ⟪C v.val,v.val⟫_ℝ ≤ 1/2 * ‖v‖^2 := hu v
  linarith only [hv]

/-- Completing the square for the compressed kinetic form. -/
theorem kinetic_dual (hs : C.IsSymmetric) (hu : ∀ y, ⟪C y,y⟫_ℝ ≤ 1/2 * ‖y‖^2)
    (hj : ∀ x, J x - compression U C (J x) = x) (x y : U) :
    2 * ⟪x,y⟫_ℝ ≤ (‖x.val‖^2 - ⟪C x.val,x.val⟫_ℝ) + ⟪J y,y⟫_ℝ := by
  let A : U →ₗ[ℝ] U := LinearMap.id - compression U C
  have ha : A.IsSymmetric := by
    intro v w
    change ⟪v - compression U C v,w⟫_ℝ = ⟪v,w - compression U C w⟫_ℝ
    rw [inner_sub_left, inner_sub_right, compression_symm U hs]
  have hJ : A (J y) = y := hj y
  have hx : ⟪A x,x⟫_ℝ = ‖x.val‖^2 - ⟪C x.val,x.val⟫_ℝ := by
    change ⟪x - compression U C x,x⟫_ℝ = _
    rw [inner_sub_left, real_inner_self_eq_norm_sq, compression_pair]
    rfl
  have h : 0 ≤ ⟪A (x - J y),x - J y⟫_ℝ :=
    le_trans (by positivity) (kinetic_lower U C hu (x - J y))
  rw [map_sub, hJ, inner_sub_left, inner_sub_right, inner_sub_right, hx, ha x (J y), hJ] at h
  linarith only [h, real_inner_comm x y, real_inner_comm (J y) y]

theorem inverse_strict (hs : C.IsSymmetric) (hu : ∀ y, ⟪C y,y⟫_ℝ ≤ 1/2 * ‖y‖^2)
    (hj : ∀ x, J x - compression U C (J x) = x) (y : U) (hy : y ≠ 0) :
    0 < ⟪J y,y⟫_ℝ := by
  have hne : J y ≠ 0 := by
    intro he
    apply hy
    simpa [he] using (hj y).symm
  calc
    0 < 1/2 * ‖J y‖^2 := by positivity
    _ ≤ ⟪J y - compression U C (J y),J y⟫_ℝ := kinetic_lower U C hu (J y)
    _ = ⟪J y,y⟫_ℝ := by
      rw [inner_sub_left, compression_symm U hs, ← inner_sub_right, hj]

end DrumProof.Phase.Channel
