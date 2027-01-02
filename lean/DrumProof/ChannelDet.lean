-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.Channel
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Phase.Channel
open Real Module

set_option autoImplicit false

variable {X : Type} [AddCommGroup X] [Module ℝ X]

theorem polarize {ι : Type} [Fintype ι] {F : LinearMap.BilinForm ℝ X}
    (hs : F.IsSymm) (e : X ≃ₗ[ℝ] (ι → ℝ)) (w : ι → ℝ)
    (hd : ∀ x, F x x = ∑ i, w i * (e x i)^2) (x y : X) :
    F x y = ∑ i, w i * e x i * e y i := by
  have h : 2 * F x y = F (x+y) (x+y) - F x x - F y y := by
    simp only [map_add, LinearMap.add_apply, hs.eq y x]
    ring
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0)
  rw [h, hd, hd, hd, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_add, Pi.add_apply]
  ring

private theorem scalar_phase (x : ℝ) :
    (x : ℂ) + Complex.I =
      (√(1 + x^2) : ℝ) * Complex.exp (↑(angle x) * Complex.I) := by
  have h : (↑(√(1 + x^2)) : ℂ) ≠ 0 := by
    exact_mod_cast (show √(1 + x^2) ≠ 0 by positivity)
  rw [Complex.exp_ofReal_mul_I, angle, cos_pi_div_two_sub, sin_pi_div_two_sub,
    sin_arctan, cos_arctan, Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_one]
  field_simp

variable [FiniteDimensional ℝ X] (A : MetricForm X) (K : LinearMap.BilinForm ℝ X) {t : ℝ}

/-- The matrix of the complex pencil K + i A in the given real basis. -/
def pencilMat (b : Basis (Fin (finrank ℝ X)) ℝ X) :
    Matrix (Fin (finrank ℝ X)) (Fin (finrank ℝ X)) ℂ :=
  Matrix.of fun i j => (K (b i) (b j) : ℂ) + Complex.I * (A.form (b i) (b j) : ℂ)

/-- The determinant has the phase of the pencil in every real basis. -/
theorem phase_det (hk : K.IsSymm) (b : Basis (Fin (finrank ℝ X)) ℝ X) :
    ∃ r : ℝ, 0 < r ∧ (pencilMat A K b).det =
      (r : ℂ) * Complex.exp (↑(A.phase hk) * Complex.I) := by
  let p := A.pencil hk
  let u := Pi.basisFun ℝ (Fin (finrank ℝ X))
  let C := LinearMap.toMatrix b u p.coords.toLinearMap
  let M := Complex.ofRealHom.mapMatrix C
  let d := fun i => (p.eig i : ℂ) + Complex.I
  have hM (i j) : M i j = (p.coords (b j) i : ℂ) := by
    simp [M, C, u, LinearMap.toMatrix_apply]
  have hK := polarize hk p.coords p.eig p.energy
  have hA := polarize A.symm p.coords (fun _ => 1) (by
    intro x
    simpa only [diag, one_mul] using p.metric x)
  have hmat : pencilMat A K b = M.transpose * Matrix.diagonal d * M := by
    ext i j
    rw [pencilMat, Matrix.of_apply, hK, hA, Complex.ofReal_sum, Complex.ofReal_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_diagonal, Matrix.transpose_apply, hM, hM]
    simp only [d, one_mul, Complex.ofReal_mul]
    ring
  have hC : C.det ≠ 0 := (p.coords.isUnit_det b u).ne_zero
  have hdet : M.det = (C.det : ℂ) := (Complex.ofRealHom.map_det C).symm
  have hd : (∏ i, d i) = (↑(∏ i, √(1 + (p.eig i)^2)) : ℂ) *
      Complex.exp (↑(A.phase hk) * Complex.I) := by
    change (∏ i, d i) = _ * Complex.exp (↑(∑ i, angle (p.eig i)) * Complex.I)
    rw [Complex.ofReal_prod, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => scalar_phase (p.eig i)
  refine ⟨C.det^2 * ∏ i, √(1 + (p.eig i)^2),
    mul_pos (sq_pos_of_ne_zero hC) (Finset.prod_pos fun i _ => by positivity), ?_⟩
  rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal,
    hdet, hd, Complex.ofReal_mul, Complex.ofReal_pow]
  ring

end DrumProof.Phase.Channel
