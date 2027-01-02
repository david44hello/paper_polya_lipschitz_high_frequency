-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.DyadicRankTrace
public import DrumProof.IndexKernel
public import DrumProof.RankDifference
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Barrier
open Module
open scoped InnerProductSpace

set_option autoImplicit false

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n k : ℕ} {p t : ℝ}

private theorem singular_rank (L : H →ₗ[ℝ] (Fin n → ℝ)) (T : H →ₗ[ℝ] H)
    (hk : LinearMap.ker L ≤ LinearMap.ker T) :
    FiniteDimensional ℝ (LinearMap.range T) ∧ finrank ℝ (LinearMap.range T) ≤ n := by
  let F := (LinearMap.ker L).liftQ T hk
  have he : LinearMap.range F = LinearMap.range T := Submodule.range_liftQ _ _ _
  let _ : FiniteDimensional ℝ (H ⧸ LinearMap.ker L) :=
    L.quotKerEquivRange.symm.finiteDimensional
  rw [← he]
  refine ⟨inferInstance,F.finrank_range_le.trans ?_⟩
  rw [L.quotKerEquivRange.finrank_eq]
  simpa [finrank_pi] using Submodule.finrank_le (LinearMap.range L)

private theorem singular_kernel (D : H →ₗ[ℝ] H)
    (h : ∀ U : Submodule ℝ H, FiniteDimensional ℝ U →
      (∀ x ∈ U, x ≠ 0 → t^8 * ‖x‖ < ‖D x‖) → finrank ℝ U ≤ n) (ht : 0 < t) :
    ∃ L : H →ₗ[ℝ] (Fin n → ℝ), ∀ x, L x = 0 → ‖D x‖ ≤ t^8 * ‖x‖ := by
  let f (x : H) := ‖D x‖^2 - (t^8)^2 * ‖x‖^2
  have hq : Phase.QuadraticOn f :=
    (Phase.QuadraticOn.sq_norm D).sub ((Phase.QuadraticOn.sq_norm LinearMap.id).mul _)
  have he (x : H) : 0 < f x ↔ t^8 * ‖x‖ < ‖D x‖ := by
    unfold f
    rw [sub_pos,← mul_pow,sq_lt_sq₀ (by positivity) (norm_nonneg _)]
  obtain ⟨L,hL⟩ := kernel_of_index (n := n) hq fun U hU hu =>
    h U hU fun x hx hx' => (he x).mp (hu x hx hx')
  exact ⟨L,fun x hx => le_of_not_gt fun hg => (hL x hx).not_gt ((he x).mpr hg)⟩

/-- A bound on the dimension of subspaces expanded by the difference yields
a symmetric approximation with at most twice the rank budget. -/
theorem singular_accuracy [CompleteSpace H] (A R : H →ₗ[ℝ] H)
    (hA : A.IsSymmetric) (hR : R.IsSymmetric)
    (h : ∀ U : Submodule ℝ H, FiniteDimensional ℝ U →
      (∀ x ∈ U, x ≠ 0 → t^8 * ‖x‖ < ‖(R - A) x‖) → finrank ℝ U ≤ n)
    (ht : 0 < t) (hn : (n : ℝ) ≤ p * logCost k t) :
    ∃ B, Accuracy A R B k (2 * p) t := by
  let D := R - A
  have hD : D.IsSymmetric := hR.sub hA
  obtain ⟨L,hL⟩ := singular_kernel D h ht
  let Y := LinearMap.ker L
  let V := Y.topologicalClosure
  have hV : CompleteSpace V := Y.isClosed_topologicalClosure.completeSpace_coe
  let Q := V.starProjection.toLinearMap
  let P := LinearMap.id - Q
  have hP (x : H) (hx : L x = 0) : P x = 0 :=
    sub_eq_zero.mpr (V.starProjection_eq_self_iff.mpr (Y.le_topologicalClosure hx)).symm
  have hQ : Q.IsSymmetric := V.starProjection_isSymmetric
  let E := Q.comp (D.comp Q)
  have hE : E.IsSymmetric := by
    intro x y
    change ⟪Q (D (Q x)),y⟫_ℝ = ⟪x,Q (D (Q y))⟫_ℝ
    rw [hQ,hD,hQ x]
  let B := R - E
  have he : B - A = P.comp D + Q.comp (D.comp P) := by
    ext x
    simp only [B,E,P,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.comp_apply,
      LinearMap.id_apply,map_sub,D]
    abel
  obtain ⟨hf₁,hr₁⟩ := singular_rank (L.comp D) (P.comp D) fun x hx =>
    LinearMap.mem_ker.mpr (hP (D x) hx)
  obtain ⟨hf₂,hr₂⟩ := singular_rank L (Q.comp (D.comp P)) (by
    intro x hx
    change Q (D (P x)) = 0
    rw [hP x hx,map_zero,map_zero])
  obtain ⟨hf,hr⟩ := rank_add (P.comp D) (Q.comp (D.comp P))
  have hrank : finrank ℝ (LinearMap.range (P.comp D + Q.comp (D.comp P))) ≤ n + n :=
    hr.trans (Nat.add_le_add hr₁ hr₂)
  refine ⟨B,hR.sub hE,?_,?_,?_⟩
  · rw [← neg_sub,LinearMap.range_neg,he]
    exact hf
  · rw [← neg_sub,LinearMap.range_neg,he]
    refine le_trans ?_ ((add_le_add hn hn).trans_eq (by ring))
    exact_mod_cast hrank
  intro x
  have hs : (Y : Set H) ⊆ {y : H | ‖D y‖ ≤ t^8 * ‖y‖} := fun y hy => hL y hy
  have hc : IsClosed {y : H | ‖D y‖ ≤ t^8 * ‖y‖} :=
    isClosed_le hD.continuous.norm (continuous_const.mul continuous_id.norm)
  have hb : ‖D (Q x)‖ ≤ t^8 * ‖Q x‖ :=
    closure_minimal hs hc (V.starProjection_apply_mem x)
  change ‖R x - Q (D (Q x)) - R x‖ ≤ _
  rw [sub_right_comm,sub_self,zero_sub,norm_neg]
  exact (V.norm_starProjection_apply_le _).trans
    (hb.trans (mul_le_mul_of_nonneg_left (V.norm_starProjection_apply_le x) (by positivity)))

end DrumProof.Barrier
