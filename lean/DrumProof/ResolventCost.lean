-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.FormResolvent
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Barrier
open Real
open scoped InnerProductSpace

variable {F H : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {J : F →L[ℝ] H}
    {z : F} {δ : ℝ} {f : H}

/-- The weak resolvent equation in the shifted form norm. -/
def Solves (J : F →L[ℝ] H) (δ : ℝ) (f : H) (z : F) : Prop :=
  ∀ y : F, (1-δ)*⟪J z,J y⟫_ℝ + δ*⟪z,y⟫_ℝ = ⟪f,J y⟫_ℝ

def cost (J : F →L[ℝ] H) (δ : ℝ) (f : H) (y : F) :=
  ‖J y‖^2 + δ*(‖y‖^2 - ‖J y‖^2) - 2*⟪f,J y⟫_ℝ

theorem Solves.minimizes (h : Solves J δ f z) (hd : 0 < δ) (hd' : δ ≤ 1) (y : F) :
    cost J δ f z ≤ cost J δ f y := by
  have hh := h z
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at hh
  have h₁ := mul_nonneg (sub_nonneg.mpr hd') (sq_nonneg ‖J z-J y‖)
  have h₂ := mul_nonneg hd.le (sq_nonneg ‖z-y‖)
  rw [norm_sub_sq_real] at h₁ h₂
  unfold cost
  linarith only [h₁,h₂,h y,hh]

def projectionMass (w : FormModes J) (f : H) := ∑ i, ⟪J (w.z i),f⟫_ℝ^2

theorem projectionMass_le (w : FormModes J) (f : H) : projectionMass w f ≤ ‖f‖^2 := by
  simpa only [projectionMass,Real.norm_eq_abs,sq_abs] using
    w.ortho.sum_inner_products_le (s := Finset.univ) f

/-- A resolvent step attenuates coefficients below one by at most
the factor 1 + δ, even for a form with a nontrivial null space. -/
theorem Solves.projection (h : Solves J δ f z) (hd : 0 < δ) (w : FormModes J) :
    projectionMass w f ≤ (1+δ)^2 * projectionMass w (J z) := by
  unfold projectionMass
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hp := h (w.z i)
  rw [real_inner_comm (J (w.z i)),real_inner_comm (w.z i),w.weak,
    real_inner_comm (J (w.z i)) f] at hp
  have he : ⟪J (w.z i),f⟫_ℝ =
      (1+δ*w.v i)*⟪J (w.z i),J z⟫_ℝ := by linarith only [hp]
  rw [he,mul_pow]
  have hv := w.pos i
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (add_le_add le_rfl (mul_le_of_le_one_right hd.le (w.lt i).le)) 2) (sq_nonneg _)

end DrumProof.Barrier
