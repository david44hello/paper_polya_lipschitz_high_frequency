-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Tactic

@[expose] public noncomputable section

namespace DrumProof.Wronskian

open scoped Matrix Matrix.Norms.Operator

variable {n : ℕ}

/-- Conjugate transpose is continuous and real-linear. -/
def conjTransposeCLM (n : ℕ) :
    Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ where
  toFun A := Aᴴ
  map_add' := by
    intro A B
    exact Matrix.conjTranspose_add A B
  map_smul' := by
    intro r A
    simp [Matrix.conjTranspose_smul]
  cont := by
    exact (continuous_star :
      Continuous (star : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ))

/-- Conjugate transpose commutes with differentiation in a real parameter. -/
theorem hasDerivAt_conjTranspose
    {F : ℝ → Matrix (Fin n) (Fin n) ℂ}
    {F' : Matrix (Fin n) (Fin n) ℂ} {t : ℝ}
    (h : HasDerivAt F F' t) :
    HasDerivAt (fun s => (F s)ᴴ) F'ᴴ t := by
  exact (conjTransposeCLM n).hasFDerivAt.comp_hasDerivAt t h

/-- The matrix Wronskian of two matrix-valued functions. -/
def wronskian (P X : ℝ → Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  (P t)ᴴ * X t - (X t)ᴴ * P t

/-- The differential equations and Hermitian coefficients force the
Wronskian derivative to vanish at each point where the equations hold. -/
theorem hasDerivAt_wronskian_zero
    (P X : ℝ → Matrix (Fin n) (Fin n) ℂ)
    (M C : Matrix (Fin n) (Fin n) ℂ)
    (hM : M.IsHermitian) (hC : C.IsHermitian)
    {t : ℝ}
    (hP : HasDerivAt P (-(M + C) * X t) t)
    (hX : HasDerivAt X (M * P t) t) :
    HasDerivAt (wronskian P X) 0 t := by
  have hMadj : Mᴴ = M := hM
  have hCadj : Cᴴ = C := hC
  have h :=
    ((hasDerivAt_conjTranspose hP).mul hX).sub
      ((hasDerivAt_conjTranspose hX).mul hP)
  simpa only [wronskian, Matrix.conjTranspose_mul, Matrix.conjTranspose_neg,
    Matrix.conjTranspose_add, hMadj, hCadj, mul_assoc, add_comm, sub_self] using! h

/-- A function with zero derivative on a closed interval is constant there. -/
theorem eq_left_of_hasDerivAt_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {l : ℝ}
    (hl : 0 < l)
    (hf : ∀ s ∈ Set.Icc (0 : ℝ) l, HasDerivAt f 0 s)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) l) :
    f t = f 0 := by
  have hzero : (0 : ℝ) ∈ Set.Icc (0 : ℝ) l := ⟨le_rfl, hl.le⟩
  have hconv : Convex ℝ (Set.Icc (0 : ℝ) l) := convex_Icc _ _
  have hwithin : ∀ s ∈ Set.Icc (0 : ℝ) l,
      HasDerivWithinAt f (0 : E) (Set.Icc (0 : ℝ) l) s :=
    fun s hs => (hf s hs).hasDerivWithinAt
  have hbound : ∀ _s ∈ Set.Icc (0 : ℝ) l, ‖(0 : E)‖ ≤ (0 : ℝ) :=
    fun _ _ => le_of_eq norm_zero
  have hle := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => (0 : E)) hwithin hbound hzero ht
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  simpa only [zero_mul] using hle

/-- Conservation of the matrix Wronskian along the differential system. -/
theorem wronskian_constant
    (P X : ℝ → Matrix (Fin n) (Fin n) ℂ)
    (M C : Matrix (Fin n) (Fin n) ℂ)
    (hM : M.IsHermitian) (hC : C.IsHermitian)
    {l : ℝ} (hl : 0 < l)
    (hP : ∀ t ∈ Set.Icc (0 : ℝ) l,
      HasDerivAt P (-(M + C) * X t) t)
    (hX : ∀ t ∈ Set.Icc (0 : ℝ) l,
      HasDerivAt X (M * P t) t) :
    ∀ t ∈ Set.Icc (0 : ℝ) l,
      wronskian P X t = wronskian P X 0 := by
  intro t ht
  apply eq_left_of_hasDerivAt_zero hl _ ht
  intro s hs
  exact hasDerivAt_wronskian_zero P X M C hM hC (hP s hs) (hX s hs)

/-- The initial adjoint symmetry propagates throughout the interval. -/
theorem wronskian_conservation
    (P X : ℝ → Matrix (Fin n) (Fin n) ℂ)
    (M C : Matrix (Fin n) (Fin n) ℂ)
    (hM : M.IsHermitian) (hC : C.IsHermitian)
    {l : ℝ} (hl : 0 < l)
    (hP : ∀ t ∈ Set.Icc (0 : ℝ) l,
      HasDerivAt P (-(M + C) * X t) t)
    (hX : ∀ t ∈ Set.Icc (0 : ℝ) l,
      HasDerivAt X (M * P t) t)
    (hinit : (P 0)ᴴ * X 0 = (X 0)ᴴ * P 0) :
    ∀ t ∈ Set.Icc (0 : ℝ) l,
      (P t)ᴴ * X t = (X t)ᴴ * P t := by
  intro t ht
  have hconst := wronskian_constant P X M C hM hC hl hP hX t ht
  have hzero : wronskian P X 0 = 0 := sub_eq_zero.mpr hinit
  exact sub_eq_zero.mp (hconst.trans hzero)

end DrumProof.Wronskian
