-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.DefectProjection
public import DrumProof.SmallDefect
public import DrumProof.RankDifference
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Barrier
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

open Module Phase Projection Grid

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A B R D : H →ₗ[ℝ] H} {δ α t : ℝ} {domain : Submodule ℝ H} {L : H → ℝ} {n : ℕ}

theorem repair_square (A D R : H →ₗ[ℝ] H)
    [FiniteDimensional ℝ (LinearMap.range (A-D))]
    (hs : D.IsSymmetric)
    (hD : ∀ x, 0 ≤ ⟪D x,x⟫_ℝ ∧ ⟪D x,x⟫_ℝ ≤ (1+3*t^8)*‖x‖^2)
    (hr : ∀ v, ‖R v‖ ≤ ‖v‖) (he : ∀ x, ‖D x-R x‖ ≤ 3*t^8*‖x‖)
    (ht : 0 < t) (ht' : t ≤ 1/250)
    (hq : QuadraticOn (fun v : domain => L v.val)) (hi : IndexLE domain L A (t^2) n)
    (hl : ∀ v ∈ domain, L v ≤ ‖R v‖^2) :
    ∃ B : H →ₗ[ℝ] H, B.IsSymmetric ∧
      (∀ x, 0 ≤ ⟪B x,x⟫_ℝ ∧ ⟪B x,x⟫_ℝ ≤ 2*‖x‖^2) ∧
      (∀ x, ‖B x-D x‖ ≤ 7*t^6*‖x‖) ∧
      (∀ x ∈ domain, L x ≤ ‖B x‖^2 + 2*t^2*⟪B x,x⟫_ℝ) ∧
      FiniteDimensional ℝ (LinearMap.range (B-D)) ∧
      finrank ℝ (LinearMap.range (B-D)) ≤ n + finrank ℝ (LinearMap.range (A-D)) := by
  have hrev : LinearMap.range (D-A) = LinearMap.range (A-D) := by
    rw [← neg_sub A D,LinearMap.range_neg]
  have : FiniteDimensional ℝ (LinearMap.range (D-A)) := by rw [hrev]; infer_instance
  have h₁ := perturb_index (B := D) hi
  have h₂ (v : H) (hv : v ∈ domain) (hn : v ≠ 0) :
      L v < ‖D v‖^2 + t^2 * ⟪D v,v⟫_ℝ + 7*t^8*‖v‖^2 := by
    exact (hl v hv).trans_lt ((small_defect_sq (by positivity) hr he _ hn).trans_le
      (add_le_add (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (hD v).1)) le_rfl))
  obtain ⟨U,hU,hd,hp⟩ := defect_projection hs hq h₁ (by positivity) h₂
  rw [hrev] at hd
  obtain ⟨hsmall,hupper,_⟩ := small_defect_constants ht ht'
  have hu (x) : 0 ≤ ⟪D x,x⟫_ℝ ∧ ⟪D x,x⟫_ℝ ≤ 2*‖x‖^2 :=
    ⟨(hD x).1,(hD x).2.trans (mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ t^6 by positivity])
      (sq_nonneg _))⟩
  let r := 7*t^6
  have hpos : 0 ≤ r := by unfold r; positivity
  let P := U.starProjection.toLinearMap
  have hsymm : (r • P).IsSymmetric := by
    intro x y
    rw [LinearMap.smul_apply,LinearMap.smul_apply,real_inner_smul_left,real_inner_smul_right,
      show ⟪P x,y⟫_ℝ = ⟪x,P y⟫_ℝ from wall_projection_symm U x y]
  obtain ⟨hf,hf'⟩ := rank_shift D U r
  refine ⟨D + r • P,hs.add hsymm,?_,?_,?_,hf,hf'.trans hd⟩
  · intro x
    change 0 ≤ ⟪D x + r • P x,x⟫_ℝ ∧ ⟪D x + r • P x,x⟫_ℝ ≤ _
    rw [inner_add_left,real_inner_smul_left]
    have hv : 0 ≤ ⟪P x,x⟫_ℝ ∧ ⟪P x,x⟫_ℝ ≤ ‖x‖^2 := wall_projection_bounds U x
    refine ⟨add_nonneg (hD x).1 (mul_nonneg hpos hv.1),?_⟩
    exact (add_le_add (hD x).2 (mul_le_mul_of_nonneg_left hv.2 hpos)).trans
      (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right hupper (sq_nonneg _))
  · intro x
    change ‖D x + r • P x - D x‖ ≤ _
    rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hpos]
    exact mul_le_mul_of_nonneg_left (wall_projection_norm U x) hpos
  intro x hx
  have hδ : 7*t^8 ≤ t^2*r := by unfold r; exact le_of_eq (by ring)
  exact (hp x hx).trans (wall_shift U hs hu (by positivity) hpos hsmall hδ x)

end DrumProof.Barrier
