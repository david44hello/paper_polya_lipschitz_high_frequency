-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.UnitaryGenerator
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof
open Matrix Complex
open scoped ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma trace_conj_eq (U X : Matrix ι ι ℂ) (hu : U * U.conjTranspose = 1) :
    Matrix.trace (U.conjTranspose * X * U) = Matrix.trace X := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hu, Matrix.one_mul]

private lemma trace_parallelogram (U C : Matrix ι ι ℂ) (hu : U * U.conjTranspose = 1) :
    Matrix.trace ((1+U).conjTranspose * C * (1+U)) +
      Matrix.trace ((1-U).conjTranspose * C * (1-U)) =
    (Matrix.trace C + Matrix.trace C) + (Matrix.trace C + Matrix.trace C) := by
  have e : (1+U).conjTranspose * C * (1+U) + (1-U).conjTranspose * C * (1-U) =
      (C + U.conjTranspose * C * U) + (C + U.conjTranspose * C * U) := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_one]
    noncomm_ring
  rw [← Matrix.trace_add, e, Matrix.trace_add, Matrix.trace_add, trace_conj_eq U C hu]

omit [DecidableEq ι] in
private lemma trace_re_nonneg (A : Matrix ι ι ℂ) (hA : A.PosSemidef) :
    0 ≤ (Matrix.trace A).re := by
  have h : ∀ i, 0 ≤ (A i i).re := fun i =>
    (Complex.nonneg_iff.1 (hA.diag_nonneg (i := i))).1
  rw [Matrix.trace, Complex.re_sum]
  exact Finset.sum_nonneg fun i _ => h i

private lemma re_half (z : ℂ) : ((2:ℂ)⁻¹ * z).re + ((2:ℂ)⁻¹ * z).re = z.re := by
  rw [← Complex.add_re]
  congr 1
  ring

theorem kinetic_trace (U M C : Matrix ι ι ℂ) (hu : U * U.conjTranspose = 1)
    (hc : C.PosSemidef) :
    (Matrix.trace (U.conjTranspose * M * U + M +
      (2:ℂ)⁻¹ • ((1-U).conjTranspose * C * (1-U)))).re ≤
    2 * ((Matrix.trace M).re + (Matrix.trace C).re) := by
  have h0 := trace_re_nonneg _ (hc.conjTranspose_mul_mul_same (1+U))
  have h1 := congrArg Complex.re (trace_parallelogram U C hu)
  have h2 := re_half (Matrix.trace ((1-U).conjTranspose * C * (1-U)))
  simp only [Complex.add_re] at h1
  rw [Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, trace_conj_eq U M hu,
    smul_eq_mul, Complex.add_re, Complex.add_re]
  linarith

end DrumProof
