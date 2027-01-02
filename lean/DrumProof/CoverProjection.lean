-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Barrier
open Module Set
open scoped InnerProductSpace

variable {D H : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem rank_of_kernel {C : D →ₗ[ℝ] D} [FiniteDimensional ℝ (LinearMap.range C)]
    (B : D →ₗ[ℝ] H) (hk : LinearMap.ker C ≤ LinearMap.ker B) :
    FiniteDimensional ℝ (LinearMap.range B) ∧
    finrank ℝ (LinearMap.range B) ≤ finrank ℝ (LinearMap.range C) := by
  let : FiniteDimensional ℝ (D ⧸ LinearMap.ker C) :=
    FiniteDimensional.of_injective C.quotKerEquivRange.toLinearMap C.quotKerEquivRange.injective
  let F := (LinearMap.ker C).liftQ B hk
  have he : LinearMap.range F = LinearMap.range B := Submodule.range_liftQ _ _ _
  rw [← he,← C.quotKerEquivRange.finrank_eq]
  exact ⟨inferInstance,F.finrank_range_le⟩

/-- The finite-rank majorant in B4. The form C may be indefinite.
The projection is taken onto the range of the residual map, so neither a closed
range hypothesis on A nor a choice of an ambient complement is required. -/
theorem covering_projection [CompleteSpace H] (A : D →ₗ[ℝ] H) (C : D →ₗ[ℝ] D)
    [FiniteDimensional ℝ (LinearMap.range C)] (hs : C.IsSymmetric)
    (h : ∀ x, ⟪C x,x⟫_ℝ ≤ ‖A x‖^2) :
    ∃ W : Submodule ℝ H, ∃ _ : FiniteDimensional ℝ W,
      finrank ℝ W ≤ finrank ℝ (LinearMap.range C) ∧
      ∀ x, ⟪C x,x⟫_ℝ ≤ ‖W.starProjection (A x)‖^2 := by
  let S := (LinearMap.ker C).map A
  let V := S.topologicalClosure
  have hclosed : IsClosed (V : Set H) := S.isClosed_topologicalClosure
  let hw : CompleteSpace V := hclosed.completeSpace_coe
  let B : D →ₗ[ℝ] H := A - V.starProjection.toLinearMap.comp A
  have hk : LinearMap.ker C ≤ LinearMap.ker B := by
    intro x hx
    have hx' : A x ∈ V := S.le_topologicalClosure ⟨x,hx,rfl⟩
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (V.starProjection_eq_self_iff.mpr hx').symm)
  obtain ⟨hf,hd⟩ := rank_of_kernel B hk
  let W := LinearMap.range B
  have hV : V ≤ Wᗮ := by
    intro y hy
    apply (Submodule.mem_orthogonal' _ _).mpr
    rintro _ ⟨x,rfl⟩
    exact (Submodule.mem_orthogonal _ _).mp (V.sub_starProjection_mem_orthogonal (A x)) y hy
  refine ⟨W,hf,hd,?_⟩
  intro x
  have he : W.starProjection (A x) = A x - V.starProjection (A x) := by
    have h₁ : A x - V.starProjection (A x) ∈ W := ⟨x,rfl⟩
    have h₂ : V.starProjection (A x) ∈ Wᗮ := hV (V.starProjection_apply_mem _)
    have hz := W.starProjection_eq_self_iff.mpr h₁
    rwa [map_sub,W.starProjection_apply_eq_zero_iff.mpr h₂,sub_zero] at hz
  rw [he]
  have hu : (S : Set H) ⊆ {y : H | ⟪C x,x⟫_ℝ ≤ ‖A x-y‖^2} := by
    rintro _ ⟨k,hk,rfl⟩
    have hz := LinearMap.mem_ker.mp hk
    have hh := h (x-k)
    rw [map_sub,hz,sub_zero,inner_sub_right,hs x k,hz,inner_zero_right,sub_zero,map_sub] at hh
    exact hh
  have hc : IsClosed {y : H | ⟪C x,x⟫_ℝ ≤ ‖A x-y‖^2} :=
    isClosed_le continuous_const (by fun_prop)
  exact closure_minimal hu hc (V.starProjection_apply_mem _)

end DrumProof.Barrier
