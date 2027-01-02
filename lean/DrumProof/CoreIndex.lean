-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.CoreSpectrum
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Barrier.CoreSpectrum
open Module Phase
open scoped InnerProductSpace

variable {X H : Type} [AddCommGroup X] [Module ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {j : X →ₗ[ℝ] H} {A : X → ℝ} (w : CoreSpectrum j A)
    {r : ℝ} {n : ℕ}

/-- The number of low modes bounds the dimension of every strict
trial space, even before completion. -/
theorem core_rank_le (hr : r ≤ 1) (U : Submodule ℝ X) [FiniteDimensional ℝ U]
    (hu : ∀ x ∈ U, x ≠ 0 → A x < (1+r)*‖j x‖^2) :
    finrank ℝ U ≤ (w.modes.below r).card := by
  let T : U →ₗ[ℝ] (↥(w.modes.below r) → ℝ) :=
    LinearMap.pi fun k => (innerₗ H (w.e k.val)).comp (j.comp U.subtype)
  have hi : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).mpr
    intro x hx
    by_contra hn
    have he := w.modes.high hr (w.i x.val) (by
      intro k hk
      rw [w.agree]
      exact congrFun hx ⟨k,hk⟩)
    rw [w.agree,← w.norm] at he
    exact (hu x.val x.property (fun h => hn (Subtype.ext h))).not_ge he
  simpa [finrank_pi] using LinearMap.finrank_le_finrank_of_injective hi

/-- Conversely a finite cap on the strict trial dimensions gives an
upper bound on the count. A finite-rank majorant extends by density,
so there is no assumption that the eigenvectors lie in the core. -/
theorem count_le_of_core_rank [CompleteSpace H] (hq : QuadraticOn A)
    (hp : ∀ x, x ≠ 0 → 0 < A x) (hr : 0 < 1+r)
    (h : ∀ U : Submodule ℝ X, FiniteDimensional ℝ U →
      (∀ x ∈ U, x ≠ 0 → A x < (1+r)*‖j x‖^2) → finrank ℝ U ≤ n) :
    (w.modes.below r).card ≤ n := by
  obtain ⟨V,hV,hn,hv⟩ := index_projection j
    (((QuadraticOn.sq_norm j).mul (1+r)).sub hq) hr
    (fun x hx => sub_lt_self _ (hp x hx))
    (fun U hf hu => h U hf fun x hx hx' => sub_pos.mp (hu x hx hx'))
  have he : ∀ y, (1+r)*‖w.J y‖^2 - ‖y‖^2 ≤ (1+r)*‖V.starProjection (w.J y)‖^2 := by
    apply isClosed_property w.dense
      (isClosed_le (by fun_prop) (by fun_prop))
    intro x
    rw [w.agree,← w.norm]
    exact hv x
  let T := V.orthogonalProjectionOnto.toLinearMap.comp
    (w.J.toLinearMap.comp (w.modes.synth r))
  have hi : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).mpr
    intro a ha
    by_contra hne
    have hz : V.starProjection (w.J (w.modes.synth r a)) = 0 :=
      congrArg Subtype.val ha
    have ht := he (w.modes.synth r a)
    rw [hz,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero] at ht
    exact (w.modes.low r hne).not_ge (sub_nonpos.mp ht)
  simpa [finrank_pi] using (LinearMap.finrank_le_finrank_of_injective hi).trans hn

end DrumProof.Barrier.CoreSpectrum
