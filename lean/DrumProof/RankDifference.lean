-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.RankTrace
public import DrumProof.WallShift
import Mathlib.Tactic

@[expose] public noncomputable section
set_option autoImplicit false

namespace DrumProof.Barrier
open Module

section
variable {H : Type*} [AddCommGroup H] [Module ℝ H]

theorem rank_add (A B : H →ₗ[ℝ] H)
    [FiniteDimensional ℝ (LinearMap.range A)] [FiniteDimensional ℝ (LinearMap.range B)] :
    FiniteDimensional ℝ (LinearMap.range (A + B)) ∧
    finrank ℝ (LinearMap.range (A + B)) ≤
      finrank ℝ (LinearMap.range A) + finrank ℝ (LinearMap.range B) := by
  have h := LinearMap.range_add_le A B
  refine ⟨Submodule.finiteDimensional_of_le h,(Submodule.finrank_mono h).trans ?_⟩
  rw [← Submodule.finrank_sup_add_finrank_inf_eq]
  exact Nat.le_add_right _ _

theorem rank_step (A B C : H →ₗ[ℝ] H)
    [FiniteDimensional ℝ (LinearMap.range (A - B))]
    [FiniteDimensional ℝ (LinearMap.range (B - C))] :
    FiniteDimensional ℝ (LinearMap.range (A - C)) ∧
    finrank ℝ (LinearMap.range (A - C)) ≤
      finrank ℝ (LinearMap.range (A - B)) + finrank ℝ (LinearMap.range (B - C)) := by
  rw [← sub_add_sub_cancel A B C]
  exact rank_add (A - B) (B - C)

end

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem rank_shift (A : H →ₗ[ℝ] H) (U : Submodule ℝ H) [FiniteDimensional ℝ U] (r : ℝ) :
    FiniteDimensional ℝ (LinearMap.range ((A + r • U.starProjection.toLinearMap) - A)) ∧
    finrank ℝ (LinearMap.range ((A + r • U.starProjection.toLinearMap) - A)) ≤
      finrank ℝ U := by
  rw [add_sub_cancel_left]
  have h := (LinearMap.range_smul_le_range U.starProjection.toLinearMap r).trans_eq
    U.range_starProjection
  exact ⟨Submodule.finiteDimensional_of_le h,Submodule.finrank_mono h⟩

theorem rank_shift_rev (A : H →ₗ[ℝ] H) (U : Submodule ℝ H) [FiniteDimensional ℝ U] (r : ℝ) :
    FiniteDimensional ℝ (LinearMap.range (A - (A + r • U.starProjection.toLinearMap))) ∧
    finrank ℝ (LinearMap.range (A - (A + r • U.starProjection.toLinearMap))) ≤
      finrank ℝ U := by
  rw [← neg_sub,LinearMap.range_neg]
  exact rank_shift A U r

end DrumProof.Barrier
