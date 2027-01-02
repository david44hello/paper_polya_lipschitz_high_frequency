-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.Restriction
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid
open Module LowBand
open scoped InnerProductSpace

variable {V X Y F G : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup G] [InnerProductSpace ℝ G]

omit [InnerProductSpace ℝ Y] in
theorem three_term_bound (x y z : Y) :
    ‖x+y+z‖^2 ≤ 3*(‖x‖^2 + ‖y‖^2 + ‖z‖^2) := by
  have ht : ‖x+y+z‖ ≤ ‖x‖+‖y‖+‖z‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) ht 2,sq_nonneg (‖x‖-‖y‖),
    sq_nonneg (‖x‖-‖z‖),sq_nonneg (‖y‖-‖z‖)]

/-- Both restrictions act on the original trials. P and Q are the weighted Fourier
inputs on the small and large bands. The three summands on the potential support
are lo, hi and tail. No restriction is imposed on the low-frequency summand. -/
theorem joint_conditions (P : V →ₗ[ℝ] F) (Q : V →ₗ[ℝ] G) (out : V →ₗ[ℝ] X)
    (lo hi tail : V →ₗ[ℝ] Y) (excess base : V → ℝ)
    (hsub : ∀ v, ‖P v‖^2 ≤ ‖Q v‖^2)
    {γ b M c d : ℝ} (hg : 0 < γ) (hb : 0 < b) (hm : 0 < M)
    (ht : ∀ v, 3*M*‖tail v‖^2 ≤ γ*excess v)
    (h₁ : TraceBound ⊤ P out c) (h₂ : TraceBound ⊤ Q hi d) :
    ∃ m : ℕ, γ*m ≤ 2*b*c + 6*M*d ∧ ∃ D : V →ₗ[ℝ] (Fin m → ℝ),
      ∀ v, D v = 0 →
        base v - γ*(‖Q v‖^2+excess v) + b*‖out v‖^2 - 3*M*‖lo v‖^2 ≤
          base v - M*‖lo v + hi v + tail v‖^2 := by
  obtain ⟨m,hm₁,D₁,hD₁⟩ := h₁.conditions (Real.sqrt_pos.mpr (show 0 < γ/(2*b) by positivity))
  obtain ⟨n,hn₂,D₂,hD₂⟩ := h₂.conditions (Real.sqrt_pos.mpr (show 0 < γ/(6*M) by positivity))
  rw [Real.sq_sqrt (by positivity),← mul_div_assoc,div_le_iff₀ (by positivity)] at hm₁ hn₂
  have hd : finrank ℝ ((Fin m → ℝ) × (Fin n → ℝ)) = m+n := by simp [finrank_prod]
  let e := (finBasisOfFinrankEq ℝ _ hd).equivFun
  refine ⟨m+n,?_,e.toLinearMap.comp (D₁.prod D₂),?_⟩
  · rw [Nat.cast_add]
    linarith only [hm₁,hn₂]
  intro v hv
  have he : (D₁ v,D₂ v) = 0 := e.injective (by rw [map_zero]; exact hv)
  have ha := pow_le_pow_left₀ (norm_nonneg _) (hD₁ v Submodule.mem_top (congrArg Prod.fst he)) 2
  have hb' := pow_le_pow_left₀ (norm_nonneg _) (hD₂ v Submodule.mem_top (congrArg Prod.snd he)) 2
  rw [mul_pow,Real.sq_sqrt (by positivity),div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)] at ha hb'
  linarith only [ha,hb',ht v,mul_le_mul_of_nonneg_left (hsub v) hg.le,
    mul_le_mul_of_nonneg_left (three_term_bound (lo v) (hi v) (tail v)) hm.le]

omit [InnerProductSpace ℝ Y] in
/-- The high-frequency tail condition follows from the energy on that tail. -/
theorem cutoff_suffices {γ M J : ℝ} (hg : 0 ≤ γ) (hJ : 3*M ≤ γ*(J^2-1))
    {v : Y} {L : ℝ} (he : (J^2-1)*‖v‖^2 ≤ L) : 3*M*‖v‖^2 ≤ γ*L := by
  linarith only [mul_le_mul_of_nonneg_left he hg,mul_le_mul_of_nonneg_right hJ (sq_nonneg ‖v‖)]

end DrumProof.Grid
