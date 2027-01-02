-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.BallConditions
public import DrumProof.SectionEnergies
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set Module
open scoped ContDiff

set_option autoImplicit false

variable {d : ℕ} {F : Set (E d)} {V : Submodule ℝ (E d → ℝ)}
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

private def trialDerivative (T : V →ₗ[ℝ] (E d → G)) (hT : ∀ v, Differentiable ℝ (T v)) :
    V →ₗ[ℝ] (E d → E d →L[ℝ] G) where
  toFun v := fderiv ℝ (T v)
  map_add' v w := by
    funext x
    rw [map_add]
    exact fderiv_add (hT v x) (hT w x)
  map_smul' c v := by
    funext x
    rw [map_smul]
    exact fderiv_const_smul (hT v x) c

private theorem trial_family_bound (L : V ≃ₗ[ℝ] (Fin (finrank ℝ V) → ℝ))
    (T : V →ₗ[ℝ] (E d → G)) (hc : ∀ v, Continuous (T v))
    (hs : ∀ v, HasCompactSupport (T v)) :
    ∃ C : ℝ, ∀ v : V, ∀ x : E d, ‖T v x‖ ≤ C * ‖L v‖ := by
  let b := Basis.ofEquivFun L
  choose A hA using fun i => (hs (b i)).exists_bound_of_continuous (hc (b i))
  refine ⟨∑ i, A i, fun v x => ?_⟩
  have hv : ∑ i, L v i • b i = v := by
    simpa only [b, Basis.equivFun_ofEquivFun] using b.sum_equivFun v
  have hx : T v x = ∑ i, L v i • T (b i) x := by
    simpa only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply] using
      (congrFun (congrArg T hv) x).symm
  rw [hx, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, mul_comm]
  exact mul_le_mul (hA i x) (norm_le_pi_norm (L v) i) (norm_nonneg _)
    ((norm_nonneg _).trans (hA i x))

/-- One coordinate bound controls every trial function and its derivative,
including their variation between arbitrary physical points. -/
theorem uniform_trial_bounds [FiniteDimensional ℝ V] (hv : V ≤ testFunctions F)
    (L : V ≃ₗ[ℝ] (Fin (finrank ℝ V) → ℝ)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ v : V, ∀ x y : E d,
      |v.val x| ≤ C * ‖L v‖ ∧
      ‖fderiv ℝ v.val x‖ ≤ C * ‖L v‖ ∧
      |v.val x - v.val y| ≤ C * ‖L v‖ * dist x y ∧
      ‖fderiv ℝ v.val x - fderiv ℝ v.val y‖ ≤ C * ‖L v‖ * dist x y := by
  have h (v : V) : v.val ∈ testFunctions F := hv v.property
  have hd (v : V) : Differentiable ℝ v.val := (h v).1.differentiable (by simp)
  let D := trialDerivative V.subtype hd
  have hD (v : V) : ContDiff ℝ ∞ (D v) := (h v).1.fderiv_right (by simp)
  have hs (v : V) : HasCompactSupport (D v) := (h v).2.1.fderiv ℝ
  have hd' (v : V) : Differentiable ℝ (D v) := (hD v).differentiable (by simp)
  obtain ⟨A,hA⟩ := trial_family_bound L V.subtype (fun v => (h v).1.continuous)
    (fun v => (h v).2.1)
  obtain ⟨B,hB⟩ := trial_family_bound L D (fun v => (hD v).continuous) hs
  obtain ⟨H,hH⟩ := trial_family_bound L (trialDerivative D hd')
    (fun v => (hD v).continuous_fderiv (by simp)) (fun v => (hs v).fderiv ℝ)
  let C := max 1 (max A (max B H))
  have hC : max 1 (max A (max B H)) ≤ C := le_rfl
  simp only [max_le_iff] at hC
  obtain ⟨hc, ha, hb, hh⟩ := hC
  refine ⟨C, hc, fun v x y => ?_⟩
  have h₀ : ‖v.val x‖ ≤ C * ‖L v‖ :=
    (hA v x).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
  have h₁ (z : E d) : ‖fderiv ℝ v.val z‖ ≤ C * ‖L v‖ :=
    (hB v z).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  have h₂ (z : E d) : ‖fderiv ℝ (D v) z‖ ≤ C * ‖L v‖ :=
    (hH v z).trans (mul_le_mul_of_nonneg_right hh (norm_nonneg _))
  rw [← Real.norm_eq_abs, ← Real.norm_eq_abs, dist_eq_norm]
  refine ⟨h₀, h₁ x, ?_, ?_⟩
  · exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hd v z) (fun z _ => h₁ z) (mem_univ y) (mem_univ x)
  · exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hd' v z) (fun z _ => h₂ z) (mem_univ y) (mem_univ x)

end DrumProof.Grid.Frequency
