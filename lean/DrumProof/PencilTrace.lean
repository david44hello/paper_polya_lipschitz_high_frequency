-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.ChannelPencil
public import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Phase.Channel
open Module

set_option autoImplicit false

variable {X : Type} [AddCommGroup X] [Module ℝ X]
    (A : MetricForm X) {Q : X → ℝ} {ι : Type} [Fintype ι] (p : Pencil Q (diag A.form) ι)

/-- The quadratic identity determines the diagonal entries in the pencil basis,
even when the operator is not symmetric. -/
theorem trace_of_pencil [FiniteDimensional ℝ X] (T : X →ₗ[ℝ] X) (h : ∀ x, A.form (T x) x = Q x) :
    ∑ i, p.eig i = LinearMap.trace ℝ X T := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℝ (Basis.ofEquivFun p.coords), Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Basis.ofEquivFun_repr_apply,
    Basis.coe_ofEquivFun]
  have hi := h (p.coords.symm (Pi.single i 1))
  rw [metric_coords A p, p.energy] at hi
  simpa [Pi.single_apply] using hi.symm

/-- Realize arbitrary weights in the pencil coordinates by an operator with
the corresponding quadratic form and trace. -/
theorem diagonal_map [FiniteDimensional ℝ X] (w : ι → ℝ) :
    ∃ U : X →ₗ[ℝ] X, (∀ x, A.form (U x) x = ∑ i, w i * (p.coords x i)^2) ∧
      LinearMap.trace ℝ X U = ∑ i, w i := by
  let U : X →ₗ[ℝ] X := p.coords.symm.toLinearMap.comp
    (LinearMap.pi fun i => w i • (LinearMap.proj i).comp p.coords.toLinearMap)
  have h (x : X) : A.form (U x) x = ∑ i, w i * (p.coords x i)^2 := by
    rw [metric_coords A p]
    simp [U, pow_two, mul_assoc]
  let q : Pencil (fun x => ∑ i, w i * (p.coords x i)^2) (diag A.form) ι :=
    ⟨p.coords, w, p.metric, fun _ => rfl⟩
  exact ⟨U, h, (trace_of_pencil A q U h).symm⟩

end DrumProof.Phase.Channel
