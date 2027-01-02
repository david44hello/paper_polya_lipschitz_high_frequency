-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.WallSaving
public import DrumProof.CorrectionRank
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Barrier
open Real
open scoped InnerProductSpace

set_option autoImplicit false

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N : ℕ}
    (e : Fin N → H) (v : Fin N → ℝ)

/-- The square root of the occupied mass on the given modes. -/
def eigRoot : H →ₗ[ℝ] H where
  toFun x := ∑ i, (√(mass (v i)) * ⟪e i,x⟫_ℝ) • e i
  map_add' x y := by
    simp only [inner_add_right,mul_add,add_smul,Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [RingHom.id_apply,real_inner_smul_right,Finset.smul_sum,smul_smul]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_left_comm]

theorem eigRoot_apply (x : H) :
    eigRoot e v x = ∑ i, (√(mass (v i)) * ⟪e i,x⟫_ℝ) • e i := rfl

theorem eigRoot_symm : (eigRoot e v).IsSymmetric := by
  intro x y
  rw [eigRoot_apply,eigRoot_apply,sum_inner,inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left,real_inner_smul_right,real_inner_comm (e i) x,mul_right_comm]

theorem eigRoot_pair (x : H) :
    ⟪eigRoot e v x,x⟫_ℝ = ∑ i, √(mass (v i)) * ⟪e i,x⟫_ℝ^2 := by
  rw [eigRoot_apply,sum_inner]
  simp only [real_inner_smul_left,sq,mul_assoc]

theorem eigRoot_pos (x : H) : 0 ≤ ⟪eigRoot e v x,x⟫_ℝ := by
  rw [eigRoot_pair]
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (sqrt_nonneg _) (sq_nonneg _)

theorem eigRoot_square (he : Orthonormal ℝ e) (x : H) :
    ‖eigRoot e v x‖^2 = ∑ i, mass (v i) * ⟪e i,x⟫_ℝ^2 := by
  rw [← real_inner_self_eq_norm_sq,eigRoot_apply,sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left,he.inner_right_fintype (fun j => √(mass (v j)) * ⟪e j,x⟫_ℝ) i,
    ← sq,mul_pow,Real.sq_sqrt (show 0 ≤ mass (v i) from le_max_right _ _)]

theorem eigRoot_contract (he : Orthonormal ℝ e) (hv : ∀ i, 0 ≤ v i) (x : H) :
    ‖eigRoot e v x‖ ≤ ‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg x)
  rw [eigRoot_square e v he]
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (he.sum_inner_products_le x)
  rw [Real.norm_eq_abs,sq_abs]
  exact mul_le_of_le_one_left (sq_nonneg _) (max_le (sub_le_self _ (hv i)) zero_le_one)

theorem eigRoot_trace (he : Orthonormal ℝ e) : TraceLE (eigRoot e v) (half v) := by
  intro ι _ f hf
  simp_rw [eigRoot_pair]
  rw [Finset.sum_comm,half]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.mul_sum]
  apply mul_le_of_le_one_right (sqrt_nonneg _)
  simpa only [Real.norm_eq_abs,sq_abs,real_inner_comm (e i),he.1 i,one_pow] using
    hf.sum_inner_products_le (s := Finset.univ) (e i)

end DrumProof.Barrier
