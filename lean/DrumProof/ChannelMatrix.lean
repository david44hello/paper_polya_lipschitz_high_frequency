-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.Channel
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Phase.Channel
open Real Module

set_option autoImplicit false

variable {X : Type} [AddCommGroup X] [Module ℝ X]

/-- A rank-one change in each argument of the complex form gives a determinant
identity without any invertibility assumption on the changes or the forms. -/
theorem rotated_det [FiniteDimensional ℝ X] (A : MetricForm X) {K L : LinearMap.BilinForm ℝ X}
    (b : Basis (Fin (finrank ℝ X)) ℝ X) (v : X) (l m : X →ₗ[ℝ] ℝ) (z : ℂ)
    (h : ∀ x y : X, (L (x + l x • v) y : ℂ) + Complex.I * (A.form (x + l x • v) y : ℂ) =
      (K x y : ℂ) + Complex.I * (A.form x y : ℂ) +
        z * (m y : ℂ) * ((K x v : ℂ) + Complex.I * (A.form x v : ℂ))) :
    (↑(1 + l v) : ℂ) *
      (Matrix.of fun i j => (L (b i) (b j) : ℂ) + Complex.I * (A.form (b i) (b j) : ℂ)).det =
    (1 + z * (m v : ℂ)) *
      (Matrix.of fun i j => (K (b i) (b j) : ℂ) + Complex.I * (A.form (b i) (b j) : ℂ)).det := by
  let w := fun i => (b.repr v i : ℂ)
  let u := fun (f : X →ₗ[ℝ] ℝ) i => (f (b i) : ℂ)
  let P := fun (F : LinearMap.BilinForm ℝ X) =>
    Matrix.of fun i j => (F (b i) (b j) : ℂ) + Complex.I * (A.form (b i) (b j) : ℂ)
  have eval (f : X →ₗ[ℝ] ℝ) : w ⬝ᵥ u f = (f v : ℂ) := by
    simpa only [dotProduct, w, u, map_sum, map_smul, smul_eq_mul, Complex.ofReal_sum,
      Complex.ofReal_mul] using congrArg (fun x => (f x : ℂ)) (b.sum_repr v)
  have eval₂ (f g : X →ₗ[ℝ] ℝ) :
      w ⬝ᵥ (u f + Complex.I • u g) = (f v : ℂ) + Complex.I * (g v : ℂ) := by
    rw [dotProduct_add, dotProduct_smul, eval, eval, smul_eq_mul]
  have hmat : (1 + Matrix.vecMulVec (u l) w) * P L =
      P K * (1 + Matrix.vecMulVec w (z • u m)) := by
    rw [add_mul, one_mul, Matrix.vecMulVec_mul, mul_add, mul_one, Matrix.mul_vecMulVec]
    apply Matrix.ext
    intro i j
    have col : Matrix.vecMul w (P L) j =
        (L v (b j) : ℂ) + Complex.I * (A.form v (b j) : ℂ) :=
      eval₂ (L.flip (b j)) (A.form.flip (b j))
    have row : Matrix.mulVec (P K) w i =
        (K (b i) v : ℂ) + Complex.I * (A.form (b i) v : ℂ) := by
      rw [Matrix.mulVec_apply, dotProduct_comm]
      exact eval₂ (K (b i)) (A.form (b i))
    rw [Matrix.add_apply, Matrix.add_apply, Matrix.vecMulVec_apply, Matrix.vecMulVec_apply,
      col, row]
    have hij := h (b i) (b j)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      Complex.ofReal_add, Complex.ofReal_mul] at hij
    simp only [P, Matrix.of_apply, u, Pi.smul_apply, smul_eq_mul]
    linear_combination hij
  have det_update (a c : Fin (finrank ℝ X) → ℂ) :
      (1 + Matrix.vecMulVec a c).det = 1 + c ⬝ᵥ a := by
    rw [Matrix.vecMulVec_eq Unit, Matrix.det_one_add_replicateCol_mul_replicateRow]
  have hd := congrArg Matrix.det hmat
  rw [Matrix.det_mul, Matrix.det_mul, det_update, det_update, eval,
    dotProduct_comm (z • u m) w, dotProduct_smul, eval, smul_eq_mul, mul_comm (P K).det] at hd
  rw [Complex.ofReal_add, Complex.ofReal_one]
  exact hd

end DrumProof.Phase.Channel
