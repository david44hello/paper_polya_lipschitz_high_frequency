-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic

@[expose] public noncomputable section

namespace DrumProof.UnitaryGenerator

open scoped Matrix ComplexOrder
open Complex (I)

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {M C U Zp Zm dZp dZm dU R : Matrix n n ℂ}

theorem generator_identity
    (hU : Uᴴ * U = 1)
    (hR : Zm * R = 1)
    (hZ : Zp = U * Zm)
    (hdZp : dZp = I • (M * Zp) + (I / 2) • (C * (Zp - Zm)))
    (hdZm : dZm = (-I) • (M * Zm) + (I / 2) • (C * (Zp - Zm)))
    (hprod : dZp = dU * Zm + U * dZm) :
    (-I) • (Uᴴ * dU) =
      Uᴴ * M * U + M + (2 : ℂ)⁻¹ • ((1 - U)ᴴ * C * (1 - U)) := by
  have hdu : Uᴴ * dU * Zm = Uᴴ * dZp - dZm := by
    rw [hprod, mul_add, ← mul_assoc Uᴴ U, hU, one_mul,
      add_sub_cancel_right, mul_assoc]
  have hCterm : (1 - U)ᴴ * C * (1 - U) * Zm =
      Uᴴ * (C * (Zp - Zm)) - C * (Zp - Zm) := by
    rw [hZ, Matrix.conjTranspose_sub, Matrix.conjTranspose_one]
    noncomm_ring
  have hgen : Uᴴ * dU * Zm =
      I • ((Uᴴ * M * U + M + (2 : ℂ)⁻¹ • ((1 - U)ᴴ * C * (1 - U))) * Zm) := by
    rw [hdu, hdZp, hdZm, add_mul, add_mul, smul_mul_assoc, hCterm]
    simp only [hZ, mul_add, mul_smul_comm, mul_assoc, div_eq_mul_inv]
    module
  have hcancel {A B : Matrix n n ℂ} (h : A * Zm = B * Zm) : A = B := by
    simpa only [mul_assoc, hR, mul_one] using
      congrArg (fun X : Matrix n n ℂ => X * R) h
  apply hcancel
  rw [smul_mul_assoc, hgen, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]

theorem generator_form_posDef
    (hM : M.PosDef) (hC : C.PosSemidef) :
    (Uᴴ * M * U + M + (2 : ℂ)⁻¹ • ((1 - U)ᴴ * C * (1 - U))).PosDef := by
  have htwo : (0 : ℂ) < 2 := by
    rw [← one_add_one_eq_two]
    exact add_pos zero_lt_one zero_lt_one
  have hhalf : 0 ≤ (2 : ℂ)⁻¹ :=
    (RCLike.inv_pos_of_pos htwo).le
  have hbase : (Uᴴ * M * U + M).PosDef :=
    Matrix.PosDef.posSemidef_add
      (hM.posSemidef.conjTranspose_mul_mul_same U) hM
  exact hbase.add_posSemidef
    ((hC.conjTranspose_mul_mul_same (1 - U)).smul hhalf)

theorem generator_posDef
    (hU : Uᴴ * U = 1)
    (hR : Zm * R = 1)
    (hZ : Zp = U * Zm)
    (hdZp : dZp = I • (M * Zp) + (I / 2) • (C * (Zp - Zm)))
    (hdZm : dZm = (-I) • (M * Zm) + (I / 2) • (C * (Zp - Zm)))
    (hprod : dZp = dU * Zm + U * dZm)
    (hM : M.PosDef) (hC : C.PosSemidef) :
    ((-I) • (Uᴴ * dU)).PosDef := by
  rw [generator_identity hU hR hZ hdZp hdZm hprod]
  exact generator_form_posDef hM hC

end DrumProof.UnitaryGenerator
