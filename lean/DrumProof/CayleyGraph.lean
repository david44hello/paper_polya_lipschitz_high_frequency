-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

@[expose] public noncomputable section

namespace DrumProof.CayleyGraph

open Matrix
open scoped ComplexOrder

variable {ι : Type*}

def zPlus (P X : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  P + Complex.I • X

def zMinus (P X : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  P - Complex.I • X

variable [Fintype ι] {P X : Matrix ι ι ℂ}

theorem gram_eq (hPX : Pᴴ * X = Xᴴ * P) :
    (zPlus P X)ᴴ * zPlus P X = (zMinus P X)ᴴ * zMinus P X := by
  have hI : star Complex.I = -Complex.I := Complex.conj_I
  have hcross : (Complex.I • X)ᴴ * P = -(Pᴴ * (Complex.I • X)) := by
    rw [Matrix.conjTranspose_smul, hI, Matrix.smul_mul, Matrix.mul_smul,
      hPX, neg_smul]
  simp only [zPlus, zMinus, Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
    Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, hcross]
  abel

theorem zMinus_mulVec_eq_zero_iff (hPX : Pᴴ * X = Xᴴ * P) (v : ι → ℂ) :
    zMinus P X *ᵥ v = 0 ↔ P *ᵥ v = 0 ∧ X *ᵥ v = 0 := by
  constructor
  · intro hm
    have hp : zPlus P X *ᵥ v = 0 := by
      apply (Matrix.conjTranspose_mul_self_mulVec_eq_zero (zPlus P X) v).mp
      rw [gram_eq hPX]
      exact (Matrix.conjTranspose_mul_self_mulVec_eq_zero (zMinus P X) v).mpr hm
    rw [zMinus, Matrix.sub_mulVec, Matrix.smul_mulVec, sub_eq_zero] at hm
    rw [zPlus, Matrix.add_mulVec, Matrix.smul_mulVec, ← hm, ← two_smul ℂ] at hp
    have hP : P *ᵥ v = 0 :=
      (smul_eq_zero_iff_right (two_ne_zero : (2 : ℂ) ≠ 0)).mp hp
    have hX : Complex.I • (X *ᵥ v) = 0 := hm.symm.trans hP
    exact ⟨hP, (smul_eq_zero_iff_right Complex.I_ne_zero).mp hX⟩
  · rintro ⟨hP, hX⟩
    rw [zMinus, Matrix.sub_mulVec, Matrix.smul_mulVec, hP, hX, smul_zero, sub_zero]

theorem zMinus_mulVec_injective (hPX : Pᴴ * X = Xᴴ * P)
    (hker : ∀ v : ι → ℂ, P *ᵥ v = 0 → X *ᵥ v = 0 → v = 0) :
    Function.Injective (zMinus P X).mulVec := by
  intro v w hvw
  apply sub_eq_zero.mp
  have hz : zMinus P X *ᵥ (v - w) = 0 := by
    rw [Matrix.mulVec_sub, hvw, sub_self]
  obtain ⟨hP, hX⟩ := (zMinus_mulVec_eq_zero_iff hPX (v - w)).mp hz
  exact hker (v - w) hP hX

variable [DecidableEq ι]

def cayleyU (P X : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  zPlus P X * (zMinus P X)⁻¹

theorem isUnit_zMinus (hPX : Pᴴ * X = Xᴴ * P)
    (hker : ∀ v : ι → ℂ, P *ᵥ v = 0 → X *ᵥ v = 0 → v = 0) :
    IsUnit (zMinus P X) :=
  Matrix.mulVec_injective_iff_isUnit.mp (zMinus_mulVec_injective hPX hker)

theorem det_zMinus_ne_zero (hPX : Pᴴ * X = Xᴴ * P)
    (hker : ∀ v : ι → ℂ, P *ᵥ v = 0 → X *ᵥ v = 0 → v = 0) :
    (zMinus P X).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det (zMinus P X)).mp (isUnit_zMinus hPX hker)).ne_zero

theorem mul_inv_unitary_of_gram_eq {A B : Matrix ι ι ℂ}
    (hGram : Aᴴ * A = Bᴴ * B) (hB : IsUnit B) :
    (A * B⁻¹)ᴴ * (A * B⁻¹) = 1 ∧
    (A * B⁻¹) * (A * B⁻¹)ᴴ = 1 ∧
    (A * B⁻¹) * B = A := by
  have hd : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB
  have hcongr (C : Matrix ι ι ℂ) :
      (C * B⁻¹)ᴴ * (C * B⁻¹) = (B⁻¹)ᴴ * (Cᴴ * C) * B⁻¹ := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hleft : (A * B⁻¹)ᴴ * (A * B⁻¹) = 1 := by
    rw [hcongr A, hGram, ← hcongr B, Matrix.mul_nonsing_inv B hd,
      Matrix.conjTranspose_one, Matrix.one_mul]
  exact ⟨hleft, mul_eq_one_comm.mp hleft, Matrix.nonsing_inv_mul_cancel_right B A hd⟩

theorem cayleyU_spec_of_isUnit (hPX : Pᴴ * X = Xᴴ * P)
    (hMinus : IsUnit (zMinus P X)) :
    (cayleyU P X)ᴴ * cayleyU P X = 1 ∧
    cayleyU P X * (cayleyU P X)ᴴ = 1 ∧
    cayleyU P X * zMinus P X = zPlus P X :=
  mul_inv_unitary_of_gram_eq (gram_eq hPX) hMinus

theorem cayleyU_spec (hPX : Pᴴ * X = Xᴴ * P)
    (hker : ∀ v : ι → ℂ, P *ᵥ v = 0 → X *ᵥ v = 0 → v = 0) :
    (cayleyU P X)ᴴ * cayleyU P X = 1 ∧
    cayleyU P X * (cayleyU P X)ᴴ = 1 ∧
    cayleyU P X * zMinus P X = zPlus P X :=
  cayleyU_spec_of_isUnit hPX (isUnit_zMinus hPX hker)

theorem cayley_graph (hPX : Pᴴ * X = Xᴴ * P)
    (hker : ∀ v : ι → ℂ, P *ᵥ v = 0 → X *ᵥ v = 0 → v = 0) :
    (zPlus P X)ᴴ * zPlus P X = (zMinus P X)ᴴ * zMinus P X ∧
    IsUnit (zMinus P X) ∧
    (cayleyU P X)ᴴ * cayleyU P X = 1 ∧
    cayleyU P X * (cayleyU P X)ᴴ = 1 ∧
    cayleyU P X * zMinus P X = zPlus P X :=
  ⟨gram_eq hPX, isUnit_zMinus hPX hker, cayleyU_spec hPX hker⟩

end DrumProof.CayleyGraph
