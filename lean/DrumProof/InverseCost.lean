-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

@[expose] public noncomputable section

namespace DrumProof.InverseCost

open scoped BigOperators InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (C R : E →ₗ[ℝ] E)
variable (hsym : ∀ u v : E, ⟪C u, v⟫_ℝ = ⟪u, C v⟫_ℝ)
variable (hnonneg : ∀ u : E, 0 ≤ ⟪C u, u⟫_ℝ)
variable (hhalf : ∀ u : E, ⟪C u, u⟫_ℝ ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2)

include hsym hnonneg hhalf in
theorem kineticCorrection_sub_bounds (y : E) :
    ⟪y - C y, y - C y⟫_ℝ ≤ ⟪y, y - C y⟫_ℝ ∧
    ⟪y, y - C y⟫_ℝ ≤
      ⟪y - C y, y - C y⟫_ℝ + 2 * ⟪C (y - C y), y - C y⟫_ℝ := by
  have hCy : ⟪C (C y), y⟫_ℝ = ⟪C y, C y⟫_ℝ := hsym (C y) y
  have hshift := hnonneg (y - C y - C y)
  have hcap := hhalf (C y)
  rw [← real_inner_self_eq_norm_sq] at hcap
  simp only [map_sub, inner_sub_left, inner_sub_right, hCy] at hshift ⊢
  constructor
  · linarith only [hshift, hcap, hnonneg (C y)]
  · linarith only [hshift, hcap]

variable (hR : ∀ x : E, R x - C (R x) = x)

include hsym hnonneg hhalf hR

theorem kineticCorrection_inner_bounds (x : E) :
    ⟪x, x⟫_ℝ ≤ ⟪R x, x⟫_ℝ ∧
    ⟪R x, x⟫_ℝ ≤ ⟪x, x⟫_ℝ + 2 * ⟪C x, x⟫_ℝ := by
  simpa only [hR x] using
    kineticCorrection_sub_bounds C hsym hnonneg hhalf (R x)

theorem kineticCorrection_sum_bounds {ι : Type*}
    (s : Finset ι) (v : ι → E) (m : ι → ℝ)
    (hm : ∀ i ∈ s, 0 ≤ m i) :
    (∑ i ∈ s, m i * ⟪v i, v i⟫_ℝ) ≤
      (∑ i ∈ s, m i * ⟪R (v i), v i⟫_ℝ) ∧
    (∑ i ∈ s, m i * ⟪R (v i), v i⟫_ℝ) ≤
      (∑ i ∈ s, m i * ⟪v i, v i⟫_ℝ) +
        2 * (∑ i ∈ s, m i * ⟪C (v i), v i⟫_ℝ) := by
  have hb := kineticCorrection_inner_bounds C R hsym hnonneg hhalf hR
  constructor
  · refine Finset.sum_le_sum ?_
    intro i hi
    exact mul_le_mul_of_nonneg_left (hb (v i)).1 (hm i hi)
  · rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum ?_
    intro i hi
    rw [mul_left_comm (2 : ℝ) (m i), ← mul_add]
    exact mul_le_mul_of_nonneg_left (hb (v i)).2 (hm i hi)

theorem kineticCorrection_sum_bounds_of_unit {ι : Type*} [Fintype ι]
    (v : ι → E) (m : ι → ℝ)
    (hv : ∀ i, ‖v i‖ = 1) (hm : ∀ i, 0 ≤ m i) :
    (∑ i, m i) ≤ (∑ i, m i * ⟪R (v i), v i⟫_ℝ) ∧
    (∑ i, m i * ⟪R (v i), v i⟫_ℝ) ≤
      (∑ i, m i) + 2 * (∑ i, m i * ⟪C (v i), v i⟫_ℝ) := by
  simpa only [real_inner_self_eq_norm_sq, hv, one_pow, mul_one] using
    kineticCorrection_sum_bounds C R hsym hnonneg hhalf hR
      Finset.univ v m (fun i _ => hm i)

end DrumProof.InverseCost
