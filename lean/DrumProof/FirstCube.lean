-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.Frame
public import DrumProof.LongGeometry
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid
open Set
open scoped InnerProductSpace

set_option autoImplicit false

def firstAxis (n : ℕ) : E (n+1) := EuclideanSpace.single 0 1

@[simp] theorem firstAxis_norm (n : ℕ) : ‖firstAxis n‖ = 1 := by
  simp [firstAxis]

/-- Insert a zero at the first coordinate, keeping the remaining coordinates in order. -/
def firstTrans (n : ℕ) : E n →ₗᵢ[ℝ] E (n+1) where
  toFun z := WithLp.toLp 2 (Fin.cons (α := fun _ => ℝ) 0 z)
  map_add' x y := by
    ext i
    cases i using Fin.cases <;> simp
  map_smul' c x := by
    ext i
    cases i using Fin.cases <;> simp
  norm_map' z := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
    simp

variable {n : ℕ}

@[simp] theorem firstTrans_zero (z : E n) : firstTrans n z 0 = 0 := by
  simp [firstTrans]

@[simp] theorem firstTrans_succ (z : E n) (i : Fin n) : firstTrans n z i.succ = z i := by
  simp [firstTrans]

/-- The coordinate frame whose first axis is the zeroth standard basis vector. -/
def firstFrame (n : ℕ) : Frame (firstAxis n) where
  trans := firstTrans n
  orthogonal z := by simp [firstAxis, EuclideanSpace.inner_single_right]
  onto x hx := by
    have h : x 0 = 0 := by simpa [firstAxis, EuclideanSpace.inner_single_right] using hx
    refine ⟨WithLp.toLp 2 (fun i : Fin n => x i.succ), ?_⟩
    ext i
    cases i using Fin.cases <;> simp [h]

@[simp] theorem firstFrame_point_zero (y : ℝ) (z : E n) :
    (firstFrame n).point (y,z) 0 = y := by
  simp [Frame.point, firstFrame, firstAxis]

@[simp] theorem firstFrame_point_succ (y : ℝ) (z : E n) (i : Fin n) :
    (firstFrame n).point (y,z) i.succ = z i := by
  simp [Frame.point, firstFrame, firstAxis]

theorem firstFrame_point_mem_cube (H : ℝ) (j : Fin (n+1) → ℤ) (y : ℝ) (z : E n) :
    (firstFrame n).point (y,z) ∈ cube (d := n+2) H j ↔
      y ∈ Ioo (H * j 0) (H * (j 0 + 1)) ∧
      z ∈ cube (d := n+1) H (fun i => j i.succ) := by
  change (∀ i : Fin (n+1), (firstFrame n).point (y,z) i ∈
    Ioo (H * j i) (H * (j i + 1))) ↔ _
  rw [Fin.forall_fin_succ, firstFrame_point_zero]
  simp only [firstFrame_point_succ]
  rfl

end DrumProof.Grid
