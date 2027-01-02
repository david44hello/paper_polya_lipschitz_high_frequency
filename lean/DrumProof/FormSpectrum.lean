-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.FormModes
public import DrumProof.PositiveSlice
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Barrier
open Module Real ContinuousLinearMap
open scoped InnerProductSpace

variable {F H : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Low modes for a compact contraction from the form space, including
the cases of an empty list or a nontrivial kernel. -/
theorem form_spectrum (J : F →L[ℝ] H) (hc : ∀ x, ‖J x‖ ≤ ‖x‖)
    (hk : IsCompactOperator J) : Nonempty (FormModes J) := by
  let T := (adjoint J).comp J
  have ht : IsCompactOperator T := hk.clm_comp (adjoint J)
  have he (x y : F) : ⟪T x,y⟫_ℝ = ⟪J x,J y⟫_ℝ := J.adjoint_inner_left y (J x)
  have hs : T.IsSymmetric := by
    intro x y
    change ⟪T x,y⟫_ℝ = ⟪x,T y⟫_ℝ
    exact (he x y).trans (J.adjoint_inner_right x (J y)).symm
  have hn (x : F) : ⟪T x,x⟫_ℝ = ‖J x‖^2 := (he x x).trans (real_inner_self_eq_norm_sq _)
  obtain ⟨ι,b,hb⟩ := Phase.compact_basis ht hs (fun x => by rw [hn]; positivity)
  choose r _ hr using hb
  obtain ⟨N,a,ha,_,hx⟩ := positive_slice T ht b r hr
  refine form_modes_of_slice hc (fun i => b (a i)) (fun i => r (a i))
    (b.orthonormal.comp a a.injective) ha ?_ ?_
  · intro i x
    rw [← he,hr,real_inner_smul_left]
  intro x
  rw [← hn]
  exact hx x

end DrumProof.Barrier
