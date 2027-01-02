-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.WallEigen
public import DrumProof.WallSpectrum
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real
open scoped InnerProductSpace

set_option autoImplicit false

variable {m : ℕ} {D : Set (E m)} {hD : MeasurableSet D} {σ : Measure (E m)}
    (w : WallSpectrum hD σ)

/-- Lift the occupied square root to the form completion, weighting each
mode by the j-th power of its energy. -/
def wallLadder (j : ℕ) : sectionSpace hD →ₗ[ℝ] w.space where
  toFun x := ∑ k, (√(Barrier.mass (w.modes.v k)) * w.modes.v k ^ j * ⟪w.e k,x⟫_ℝ) • w.modes.z k
  map_add' x y := by
    simp only [inner_add_right,mul_add,add_smul,Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [RingHom.id_apply,real_inner_smul_right,Finset.smul_sum,smul_smul]
    exact Finset.sum_congr rfl fun k _ => by rw [mul_left_comm]

private theorem wallLadder_apply (j : ℕ) (x : sectionSpace hD) :
    wallLadder w j x =
      ∑ k, (√(Barrier.mass (w.modes.v k)) * w.modes.v k ^ j * ⟪w.e k,x⟫_ℝ) • w.modes.z k := rfl

theorem wallLadder_zero (x : sectionSpace hD) :
    w.J (wallLadder w 0 x) = Barrier.eigRoot w.e w.modes.v x := by
  simp only [wallLadder_apply,pow_zero,mul_one,map_sum,map_smul,Barrier.eigRoot_apply,
    Barrier.CoreSpectrum.e]

theorem wallLadder_contract (j : ℕ) (x : sectionSpace hD) :
    ‖w.J (wallLadder w j x)‖ ≤ ‖x‖ := by
  have he : Orthonormal ℝ w.e := w.modes.ortho
  refine le_trans ?_ (Barrier.eigRoot_contract w.e w.modes.v he w.modes.pos x)
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [Barrier.eigRoot_square w.e w.modes.v he,← real_inner_self_eq_norm_sq,wallLadder_apply]
  simp only [map_sum,map_smul,w.modes.ortho.inner_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have hm : 0 ≤ Barrier.mass (w.modes.v k) := le_max_right _ _
  rw [conj_trivial,← sq,mul_right_comm _ (w.modes.v k ^ j),mul_pow,mul_pow,sq_sqrt hm,← pow_mul]
  exact mul_le_of_le_one_right (mul_nonneg hm (sq_nonneg _))
    (pow_le_one₀ (w.modes.pos k) (w.modes.lt k).le)

theorem wallLadder_weak (j : ℕ) (x : sectionSpace hD) (y : w.space) :
    ⟪wallLadder w j x,y⟫_ℝ =
      ⟪w.J (wallLadder w j x) + w.J (wallLadder w (j+1) x),w.J y⟫_ℝ := by
  simp only [wallLadder_apply,map_sum,inner_add_left,sum_inner,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h (a : ℝ) : ⟪w.J (a • w.modes.z k),w.J y⟫_ℝ = a * ⟪w.J (w.modes.z k),w.J y⟫_ℝ := by
    rw [map_smul]
    exact real_inner_smul_left (w.J (w.modes.z k)) (w.J y) a
  rw [real_inner_smul_left,w.modes.weak,h,h,pow_succ]
  ring

end DrumProof.Grid.Frequency
