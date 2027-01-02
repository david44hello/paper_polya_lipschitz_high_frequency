-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.IndexProjection
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Barrier
open UniformSpace Module Metric Set Phase
open scoped InnerProductSpace Topology

variable {X H Y : Type} [AddCommGroup X] [Module ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {j : X →ₗ[ℝ] H} {A : X → ℝ}

/-- At each positive scale the directions in the core expanded by the
volume map have bounded dimension in the form norm. -/
def FiniteIndexAtAllScales (j : X →ₗ[ℝ] H) (A : X → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ n : ℕ, ∀ U : Submodule ℝ X, FiniteDimensional ℝ U →
    (∀ x ∈ U, x ≠ 0 → 0 < ‖j x‖^2 - δ * A x) → finrank ℝ U ≤ n

private theorem core_approx (hq : QuadraticOn A) (hp : ∀ x, x ≠ 0 → 0 < A x)
    (hi : FiniteIndexAtAllScales j A) {δ : ℝ} (hd : 0 < δ) :
    ∃ (U : Submodule ℝ H) (_ : FiniteDimensional ℝ U),
      ∀ x, ‖j x - U.starProjection (j x)‖^2 ≤ δ * A x := by
  obtain ⟨n,hn⟩ := hi δ hd
  obtain ⟨U,hU,_,hu⟩ := index_projection j ((QuadraticOn.sq_norm j).sub (hq.mul δ))
    zero_lt_one (by
      intro x hx
      rw [one_mul]
      exact sub_lt_self _ (mul_pos hd (hp x hx))) hn
  refine ⟨U,hU,?_⟩
  intro x
  have he : ⟪j x,U.starProjection (j x)⟫_ℝ = ‖U.starProjection (j x)‖^2 :=
    (real_inner_comm _ _).trans (wall_projection_value U (j x))
  rw [norm_sub_sq_real,he]
  linarith only [hu x]

private theorem compact_from_core (hq : QuadraticOn A) (hp : ∀ x, x ≠ 0 → 0 < A x)
    (hi : FiniteIndexAtAllScales j A)
    (i : X →ₗ[ℝ] Y) (hr : DenseRange i) (he : ∀ x, A x = ‖i x‖^2)
    (J : Y →L[ℝ] H) (hj : ∀ x, J (i x) = j x) : IsCompactOperator J := by
  have hc : IsClosed {B : Y →L[ℝ] H | IsCompactOperator B} := isClosed_setOfPred_isCompactOperator
  apply hc.closure_subset
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨U,hU,hu⟩ := core_approx hq hp hi (δ := (ε/2)^2) (by positivity)
  let B := U.starProjection.comp J
  have hB : IsCompactOperator B :=
    (isCompactOperator_of_locallyCompactSpace_dom (U.orthogonalProjectionOnto.comp J)).clm_comp
      U.subtypeL
  refine ⟨B,hB,?_⟩
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  have closed : IsClosed {y : Y | ‖(J-B) y‖ ≤ ε / 2 * ‖y‖} :=
    isClosed_le (J-B).continuous.norm (continuous_const.mul continuous_id.norm)
  apply isClosed_property hr closed
  intro x
  change ‖J (i x) - U.starProjection (J (i x))‖ ≤ ε / 2 * ‖i x‖
  rw [hj]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,← he]
  exact hu x

/-- Complete the core with the form metric and extend its volume map.
The extension is compact. No injectivity on the completion is required. -/
theorem form_compact (hq : QuadraticOn A) (hp : ∀ x, x ≠ 0 → 0 < A x)
    (hb : ∀ x, ‖j x‖^2 ≤ A x) (hi : FiniteIndexAtAllScales j A) :
    ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F)
      (_ : CompleteSpace F) (i : X →ₗ[ℝ] F) (J : F →L[ℝ] H),
      DenseRange i ∧ (∀ x, A x = ‖i x‖^2) ∧ (∀ x, J (i x) = j x) ∧
      (∀ y, ‖J y‖ ≤ ‖y‖) ∧ IsCompactOperator J := by
  obtain ⟨B,hs,he⟩ := hq
  let b : MetricForm X := ⟨B,hs,fun x hx => (hp x hx).trans_eq (he x)⟩
  let cd := b.core
  let : NormedAddCommGroup X := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  let : InnerProductSpace ℝ X := InnerProductSpace.ofCore cd.toCore
  let e : X →ₗᵢ[ℝ] Completion X := Completion.toComplₗᵢ
  let i := e.toLinearMap
  have hd : DenseRange i := Completion.denseRange_coe
  have ha (x : X) : A x = ‖i x‖^2 := by
    rw [show ‖i x‖ = ‖x‖ from e.norm_map x]
    exact (he x).trans (real_inner_self_eq_norm_sq x)
  have hf (x : X) : ‖j x‖ ≤ 1 * ‖i x‖ := by
    rw [one_mul]
    exact le_of_sq_le_sq ((hb x).trans_eq (ha x)) (norm_nonneg _)
  let J := j.extendOfNorm i
  have hj (x : X) : J (i x) = j x := LinearMap.extendOfNorm_eq hd ⟨1,hf⟩ x
  exact ⟨Completion X,inferInstance,inferInstance,inferInstance,i,J,hd,ha,hj,
    fun y => (LinearMap.norm_extendOfNorm_apply_le hd 1 hf y).trans_eq (one_mul _),
    compact_from_core ⟨B,hs,he⟩ hp hi i hd ha J hj⟩

end DrumProof.Barrier
