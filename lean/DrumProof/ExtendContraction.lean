-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.QuadraticCoordinates
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Tactic

set_option autoImplicit false

@[expose] public noncomputable section
namespace DrumProof.Barrier
open UniformSpace

/-- Extend a contraction on a subspace via its closure in the completion of the ambient space. -/
theorem extend_contraction {X H : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (Y : Submodule ℝ X) (j : X →ₗ[ℝ] H) (h : ∀ y ∈ Y, ‖j y‖ ≤ ‖y‖) :
    ∃ Q : X →ₗ[ℝ] H, (∀ y ∈ Y, Q y = j y) ∧ ∀ x, ‖Q x‖ ≤ ‖x‖ := by
  let i : X →ₗᵢ[ℝ] Completion X := Completion.toComplₗᵢ
  let u := i.toLinearMap.comp Y.subtype
  let Z := (LinearMap.range u).topologicalClosure
  let e : Y →ₗ[ℝ] Z := u.codRestrict Z fun y =>
    (LinearMap.range u).le_topologicalClosure (LinearMap.mem_range_self u y)
  have hd : DenseRange e := by
    intro z
    apply closure_subtype.mpr
    rw [← Set.range_comp]
    exact z.property
  let f := j.comp Y.subtype
  have hf (y : Y) : ‖f y‖ ≤ 1 * ‖e y‖ := by
    change ‖j (y : X)‖ ≤ 1 * ‖i (y : X)‖
    rw [one_mul, i.norm_map]
    exact h y y.property
  let P := Z.orthogonalProjectionOnto
  refine ⟨(f.extendOfNorm e).toLinearMap.comp (P.toLinearMap.comp i.toLinearMap), ?_, ?_⟩
  · intro y hy
    let v : Y := ⟨y, hy⟩
    change f.extendOfNorm e (Z.orthogonalProjectionOnto (e v : Completion X)) = f v
    rw [Z.orthogonalProjectionOnto_mem_subspace_eq_self]
    exact LinearMap.extendOfNorm_eq hd ⟨1, hf⟩ v
  · intro x
    calc
      ‖f.extendOfNorm e (P (i x))‖ ≤ 1 * ‖P (i x)‖ :=
        LinearMap.norm_extendOfNorm_apply_le hd 1 hf _
      _ = ‖P (i x)‖ := one_mul _
      _ ≤ ‖i x‖ := Z.norm_orthogonalProjectionOnto_apply_le _
      _ = ‖x‖ := i.norm_map x

end DrumProof.Barrier
