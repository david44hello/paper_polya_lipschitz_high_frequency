-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.FormModes
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Barrier
open scoped InnerProductSpace

/-- Solve the variational resolvent equation by Lax–Milgram. Testing
against the solution controls both the form norm and the volume norm. -/
theorem form_resolvent {F H : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (J : F →L[ℝ] H) (hc : ∀ y, ‖J y‖ ≤ ‖y‖) {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1)
    (f : H) : ∃ z : F, (∀ y : F, (1-δ)*⟪J z,J y⟫_ℝ + δ*⟪z,y⟫_ℝ = ⟪f,J y⟫_ℝ) ∧
      δ*‖z‖^2 ≤ ‖f‖^2 := by
  let B : F →L[ℝ] F →L[ℝ] ℝ :=
    (1-δ) • (innerSL ℝ).bilinearComp J J + δ • innerSL ℝ
  have hB (x y : F) : B x y = (1-δ)*⟪J x,J y⟫_ℝ + δ*⟪x,y⟫_ℝ := rfl
  have hdiag (x : F) : B x x = (1-δ)*‖J x‖^2 + δ*‖x‖^2 := by
    rw [hB,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  have hlow (x : F) : δ*‖x‖^2 ≤ B x x := by
    rw [hdiag]
    exact le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hd') (sq_nonneg _))
  have hcoer : IsCoercive B := by
    refine ⟨δ,hd,fun x => ?_⟩
    rw [mul_assoc,← sq]
    exact hlow x
  obtain ⟨z,hz⟩ := hcoer.continuousLinearEquivOfBilin.surjective (ContinuousLinearMap.adjoint J f)
  have hsol (y : F) : B z y = ⟪f,J y⟫_ℝ := by
    rw [← hcoer.continuousLinearEquivOfBilin_apply,hz,ContinuousLinearMap.adjoint_inner_left]
  refine ⟨z,fun y => (hB z y).symm.trans (hsol y),(hlow z).trans ?_⟩
  have hvol : ‖J z‖^2 ≤ B z z := by
    rw [hdiag]
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hc z) 2) hd.le]
  rw [hsol] at hvol ⊢
  linarith only [hvol,real_inner_le_norm f (J z),sq_nonneg (‖f‖ - ‖J z‖)]

end DrumProof.Barrier
