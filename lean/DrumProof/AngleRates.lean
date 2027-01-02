-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

@[expose] public noncomputable section

namespace DrumProof.AngleRates

open scoped Matrix ComplexOrder

variable {n : ℕ}

theorem angle_diagonal_of_differentiated_eigenbasis
    (U V dU dV : Matrix (Fin n) (Fin n) ℂ)
    (z : Fin n → ℂ) (δ : Fin n → ℝ)
    (hz : ∀ i, star (z i) * z i = 1)
    (hV : Vᴴ * V = 1)
    (hUV : U * V = V * Matrix.diagonal z)
    (hd : dU * V + U * dV =
      dV * Matrix.diagonal z +
        V * ((2 * Complex.I) •
          (Matrix.diagonal z * Matrix.diagonal (fun i => (δ i : ℂ))))) :
    ∀ i, (Vᴴ * ((-Complex.I) • (Uᴴ * dU)) * V) i i =
      (2 : ℂ) * (δ i : ℂ) := by
  have hVV : V * Vᴴ = 1 := mul_eq_one_comm.mp hV
  have hVU : Vᴴ * U = Matrix.diagonal z * Vᴴ := by
    calc
      Vᴴ * U = Vᴴ * U * (V * Vᴴ) := by rw [hVV, mul_one]
      _ = (Vᴴ * (U * V)) * Vᴴ := by simp only [mul_assoc]
      _ = Matrix.diagonal z * Vᴴ := by
        rw [hUV, ← mul_assoc, hV, one_mul]
  have hW :
      Vᴴ * dU * V + Matrix.diagonal z * (Vᴴ * dV) =
        Vᴴ * dV * Matrix.diagonal z +
          (2 * Complex.I) •
            (Matrix.diagonal z * Matrix.diagonal (fun i => (δ i : ℂ))) := by
    have h := congrArg (fun A => Vᴴ * A) hd
    simpa only [mul_add, ← mul_assoc, hVU, hV, one_mul] using h
  have hG :
      Vᴴ * ((-Complex.I) • (Uᴴ * dU)) * V =
        (-Complex.I) • ((Matrix.diagonal z)ᴴ * (Vᴴ * dU * V)) := by
    rw [mul_smul_comm, smul_mul_assoc, ← mul_assoc,
      ← Matrix.conjTranspose_mul, hUV, Matrix.conjTranspose_mul]
    simp only [mul_assoc]
  intro i
  have hWi :
      (Vᴴ * dU * V) i i = 2 * Complex.I * (z i * (δ i : ℂ)) := by
    have hi := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ => A i i) hW
    simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply_eq] at hi
    linear_combination hi
  rw [hG, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul, hWi]
  change -Complex.I * (star (z i) * (2 * Complex.I * (z i * (δ i : ℂ)))) =
    (2 : ℂ) * (δ i : ℂ)
  calc
    _ = -(Complex.I * Complex.I) * (star (z i) * z i) *
        (2 * (δ i : ℂ)) := by ring
    _ = _ := by rw [Complex.I_mul_I, hz i]; ring

theorem trace_re_of_angle_diagonal
    (G V : Matrix (Fin n) (Fin n) ℂ) (δ : Fin n → ℝ)
    (hV : Vᴴ * V = 1)
    (hdiag : ∀ i, (Vᴴ * G * V) i i = (2 : ℂ) * (δ i : ℂ)) :
    (Matrix.trace G).re = 2 * ∑ i, δ i := by
  have hVV : V * Vᴴ = 1 := mul_eq_one_comm.mp hV
  have htrace : Matrix.trace (Vᴴ * G * V) = Matrix.trace G := by
    rw [Matrix.trace_mul_comm, ← mul_assoc, hVV, one_mul]
  rw [← htrace]
  change (∑ i : Fin n, (Vᴴ * G * V) i i).re = _
  rw [Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hdiag i]
  norm_num [Complex.mul_re]

theorem angle_pos_of_posDef
    (G V : Matrix (Fin n) (Fin n) ℂ) (δ : Fin n → ℝ)
    (hV : Vᴴ * V = 1)
    (hdiag : ∀ i, (Vᴴ * G * V) i i = (2 : ℂ) * (δ i : ℂ))
    (hG : G.PosDef) :
    ∀ i, 0 < δ i := by
  intro i
  let v : Fin n → ℂ := fun k => V k i
  have hv : v ≠ 0 := by
    intro hzero
    have hz (k : Fin n) : V k i = 0 := congrFun hzero k
    have hnorm : (Vᴴ * V) i i = 1 := by simp [hV]
    simp [Matrix.mul_apply, hz] at hnorm
  have hp : 0 < (Vᴴ * G * V) i i := by
    rw [mul_assoc]
    change 0 < star v ⬝ᵥ (G *ᵥ v)
    apply hG.dotProduct_mulVec_pos
    exact hv
  rw [hdiag i] at hp
  have hr : 0 < 2 * δ i := by
    simpa using (Complex.pos_iff.mp hp).1
  linarith only [hr]

theorem differentiated_eigenbasis_angle_rates
    (U V dU dV : Matrix (Fin n) (Fin n) ℂ)
    (z : Fin n → ℂ) (δ : Fin n → ℝ)
    (hz : ∀ i, star (z i) * z i = 1)
    (hV : Vᴴ * V = 1)
    (hUV : U * V = V * Matrix.diagonal z)
    (hd : dU * V + U * dV =
      dV * Matrix.diagonal z +
        V * ((2 * Complex.I) •
          (Matrix.diagonal z * Matrix.diagonal (fun i => (δ i : ℂ))))) :
    let G := (-Complex.I) • (Uᴴ * dU)
    (∀ i, (Vᴴ * G * V) i i = (2 : ℂ) * (δ i : ℂ)) ∧
      (Matrix.trace G).re = 2 * (∑ i, δ i) ∧
      (G.PosDef → ∀ i, 0 < δ i) := by
  intro G
  have hdiag : ∀ i, (Vᴴ * G * V) i i = (2 : ℂ) * (δ i : ℂ) :=
    angle_diagonal_of_differentiated_eigenbasis U V dU dV z δ hz hV hUV hd
  exact ⟨hdiag, trace_re_of_angle_diagonal G V δ hV hdiag,
    angle_pos_of_posDef G V δ hV hdiag⟩

end DrumProof.AngleRates
