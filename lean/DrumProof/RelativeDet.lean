-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.ChannelDet
public import DrumProof.Channel
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Phase.Channel
open Module

set_option autoImplicit false

variable {X : Type} [AddCommGroup X] [Module ℝ X]

/-- A rank-one decrease of the metric changes the pencil determinant by
a relative error at most ε when the functional has dual norm at most one. -/
theorem det_relative [FiniteDimensional ℝ X] (A B : MetricForm X)
    {K : LinearMap.BilinForm ℝ X} (hk : K.IsSymm) {u : X →ₗ[ℝ] ℝ} {ε : ℝ}
    (he : 0 ≤ ε) (hB : ∀ x y, B.form x y = A.form x y - ε * u x * u y)
    (hu : ∀ x, (u x)^2 ≤ A.form x x) :
    ∃ (b : Basis (Fin (finrank ℝ X)) ℝ X) (z : ℂ), ‖z‖ ≤ ε ∧
      (pencilMat B K b).det = (1 + z) * (pencilMat A K b).det := by
  let p := A.pencil hk
  let b := (Pi.basisFun ℝ (Fin (finrank ℝ X))).map p.coords.symm
  let a := fun i => u (b i)
  have ha : ∑ i, (a i)^2 ≤ 1 := by
    let x := p.coords.symm a
    have hx : u x = ∑ i, (a i)^2 := by
      have h := congrArg (u.comp p.coords.symm.toLinearMap) ((Pi.basisFun ℝ _).sum_repr a)
      simp only [map_sum, map_smul, smul_eq_mul, Pi.basisFun_repr] at h
      simp only [sq]
      exact h.symm
    have h := hu x
    change (u x)^2 ≤ diag A.form x at h
    rw [hx, p.metric, show p.coords x = a from p.coords.apply_symm_apply a] at h
    nlinarith [sq_nonneg ((∑ i, (a i)^2) - 1)]
  let d := fun i => (p.eig i : ℂ) + Complex.I
  have hd (i) : 1 ≤ ‖d i‖ := by
    simpa [d] using Complex.im_le_norm (d i)
  have hd₀ (i) : d i ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (hd i))
  have hK := polarize hk p.coords p.eig p.energy
  have hA := polarize A.symm p.coords (fun _ => 1) (by
    intro x
    simpa only [diag, one_mul] using p.metric x)
  have hdiag : pencilMat A K b = Matrix.diagonal d := by
    have hc (i j) : p.coords (b i) j = if j = i then 1 else 0 := by
      simp [b, Pi.single_apply]
    ext i j
    rw [pencilMat, Matrix.of_apply, hK, hA, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst j
      simp [hc, d]
    · simp [hc, hij, Ne.symm hij]
  let v := fun i => -Complex.I * (ε : ℂ) * (a i : ℂ)
  let w := fun i => (a i : ℂ) / d i
  have hmat : pencilMat B K b = (1 + Matrix.vecMulVec v w) * Matrix.diagonal d := by
    rw [add_mul, one_mul]
    ext i j
    rw [Matrix.add_apply, Matrix.mul_diagonal, Matrix.vecMulVec_apply, ← hdiag,
      mul_assoc (v i), show w j * d j = (a j : ℂ) from div_mul_cancel₀ _ (hd₀ j)]
    simp only [pencilMat, Matrix.of_apply, hB, Complex.ofReal_sub, Complex.ofReal_mul, v, a]
    ring
  let z := ∑ i, -Complex.I * (ε : ℂ) * ((a i)^2 : ℝ) / d i
  have hz : w ⬝ᵥ v = z := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [w, v, Complex.ofReal_pow]
    ring
  refine ⟨b, z, ?_, ?_⟩
  · calc
      ‖z‖ ≤ ∑ i, ‖-Complex.I * (ε : ℂ) * ((a i)^2 : ℝ) / d i‖ := norm_sum_le _ _
      _ ≤ ∑ i, ε * (a i)^2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_div, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
          Complex.norm_of_nonneg he, Complex.norm_of_nonneg (sq_nonneg _)]
        exact div_le_self (mul_nonneg he (sq_nonneg _)) (hd i)
      _ ≤ ε := by
        rw [← Finset.mul_sum]
        exact mul_le_of_le_one_right he ha
  · rw [hmat, hdiag, Matrix.det_mul, Matrix.vecMulVec_eq Unit,
      Matrix.det_one_add_replicateCol_mul_replicateRow, hz]

end DrumProof.Phase.Channel
