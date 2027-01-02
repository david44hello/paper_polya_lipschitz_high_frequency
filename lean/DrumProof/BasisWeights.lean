-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.WeakPole
public import DrumProof.WallEigen
public import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open scoped InnerProductSpace lp

set_option autoImplicit false

variable {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Parseval gives the norm bound directly from the diagonal coefficients. -/
theorem basis_bound [CompleteSpace H] (b : HilbertBasis ι ℝ H)
    {T : H →ₗ[ℝ] H} {a : ι → ℝ} {C : ℝ} (hc : 0 ≤ C) (ha : ∀ i, |a i| ≤ C)
    (ht : ∀ i x, ⟪b i,T x⟫_ℝ = a i * ⟪b i,x⟫_ℝ) (x : H) :
    ‖T x‖ ≤ C * ‖x‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg hc (norm_nonneg _))
  rw [mul_pow]
  refine hasSum_le ?_ (b.hasSum_norm_inner_sq (T x)) ((b.hasSum_norm_inner_sq x).mul_left (C^2))
  intro i
  rw [ht,norm_mul,mul_pow,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (ha i) 2) (sq_nonneg _)

/-- Multiply the basis coefficients by a real component of the pole fraction. -/
theorem basis_fraction [CompleteSpace H] (b : HilbertBasis ι ℝ H)
    {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i) {δ : ℝ} {z : ℂ} (hz : GoodPole δ z)
    (c : ℂ) {F : ℂ →L[ℝ] ℝ} (hF : ∀ w, |F w| ≤ ‖w‖) :
    ∃ P : H →ₗ[ℝ] H, (∀ i x, ⟪b i,P x⟫_ℝ = F (c / ((r i:ℂ)-z)) * ⟪b i,x⟫_ℝ) ∧
      (∀ x, ‖P x‖ ≤ ‖c‖/δ * ‖x‖) := by
  let a := fun i => F (c / ((r i:ℂ)-z))
  have ha (i : ι) : |a i| ≤ ‖c‖/δ := by
    refine (hF (c / ((r i:ℂ)-z))).trans ?_
    rw [norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hz.1 (hz.2.2.2 _ (hr i))
  have hm (u : ℓ²(ι, ℝ)) : Memℓp (fun i => a i * u i) 2 := by
    refine (u.memℓp.norm.const_mul (‖c‖/δ)).mono fun i => ?_
    rw [norm_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (ha i) (norm_nonneg _)
  let D : ℓ²(ι, ℝ) →ₗ[ℝ] ℓ²(ι, ℝ) :=
    { toFun := fun u => ⟨fun i => a i * u i,hm u⟩
      map_add' := fun u v => lp.ext (funext fun i => mul_add (a i) (u i) (v i))
      map_smul' := fun t u => lp.ext (funext fun i => mul_left_comm (a i) t (u i)) }
  let P := b.repr.symm.toLinearEquiv.toLinearMap.comp (D.comp b.repr.toLinearEquiv.toLinearMap)
  have ht (i : ι) (x : H) : ⟪b i,P x⟫_ℝ = a i * ⟪b i,x⟫_ℝ := by
    rw [← b.repr_apply_apply,← b.repr_apply_apply]
    change b.repr (b.repr.symm (D (b.repr x))) i = a i * b.repr x i
    rw [b.repr.apply_symm_apply]
    rfl
  exact ⟨P,ht,basis_bound b (div_nonneg (norm_nonneg _) hz.1.le) ha ht⟩

end DrumProof.Grid.Frequency
