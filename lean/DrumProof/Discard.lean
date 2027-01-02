-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.Restriction
public import DrumProof.CoarseSpeed
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Barrier
open Module Grid.LowBand
open scoped InnerProductSpace

variable {D H S K W F : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private theorem positive_cauchy (B : D →ₗ[ℝ] D) (hs : B.IsSymmetric)
    (hp : ∀ x, 0 ≤ ⟪B x,x⟫_ℝ) (x y : D) :
    ⟪B x,y⟫_ℝ^2 ≤ ⟪B x,x⟫_ℝ * ⟪B y,y⟫_ℝ := by
  have he := hp (⟪B y,y⟫_ℝ • x - ⟪B x,y⟫_ℝ • y)
  simp only [map_sub,map_smul,inner_sub_left,inner_sub_right,real_inner_smul_left,
    real_inner_smul_right,hs y x,real_inner_comm (B x) y] at he
  rcases (hp y).eq_or_lt with hz | hy
  · have hh : ⟪B x,y⟫_ℝ = 0 := by
      by_contra hn
      let c := -(⟪B x,x⟫_ℝ+1)/(2*⟪B x,y⟫_ℝ)
      have hc : c*(2*⟪B x,y⟫_ℝ) = -(⟪B x,x⟫_ℝ+1) := div_mul_cancel₀ _ (by positivity)
      have h := hp (x + c • y)
      simp only [map_add,map_smul,inner_add_left,inner_add_right,real_inner_smul_left,
        real_inner_smul_right,hs y x,real_inner_comm (B x) y,← hz] at h
      linarith only [hc,h]
    simp [hh,← hz]
  apply le_of_mul_le_mul_left _ hy
  linarith only [he]

/-- Control the output on the part of D outside the core using only the trace of
the reference metric there and a norm error. The conditions act on the actual
output, so no spectral projection or separation of singular values is needed. -/
theorem discard_conditions (B : D →ₗ[ℝ] D) (hs : B.IsSymmetric)
    (hp : ∀ x, 0 ≤ ⟪B x,x⟫_ℝ)
    (Q : D →ₗ[ℝ] W) (J : W →ₗ[ℝ] D) (hadj : ∀ x v, ⟪Q x,v⟫_ℝ = ⟪x,J v⟫_ℝ)
    (T : W →ₗ[ℝ] F) {C t : ℝ} (ht : 0 < t)
    (htr : TraceBound ⊤ LinearMap.id T C)
    (he : ∀ v, ⟪B (J v),J v⟫_ℝ ≤ ‖T v‖^2 + t/16 * ‖v‖^2) :
    ∃ n : ℕ, (n:ℝ) * t ≤ 16*C ∧ ∃ A : D →ₗ[ℝ] (Fin n → ℝ),
      ∀ x, A x = 0 → ‖Q (B x)‖^2 ≤ t/8 * ⟪B x,x⟫_ℝ := by
  obtain ⟨n,hn,A,hA⟩ := htr.conditions (Real.sqrt_pos.mpr (show 0 < t/16 by positivity))
  rw [Real.sq_sqrt (by positivity)] at hn
  refine ⟨n,by linarith,A.comp (Q.comp B),?_⟩
  intro x hx
  let v := Q (B x)
  have hv := hA v (Submodule.mem_top) hx
  rw [LinearMap.id_apply] at hv
  have hb := pow_le_pow_left₀ (norm_nonneg _) hv 2
  rw [mul_pow,Real.sq_sqrt (by positivity)] at hb
  have hk : ⟪B (J v),J v⟫_ℝ ≤ t/8*‖v‖^2 := by linarith [he v]
  have hc := positive_cauchy B hs hp x (J v)
  rw [← hadj,show Q (B x) = v from rfl,real_inner_self_eq_norm_sq] at hc
  change ‖v‖^2 ≤ _
  by_cases hz : v = 0
  · rw [hz,norm_zero,zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (by positivity) (hp _)
  apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hz))
  linarith only [hc,mul_le_mul_of_nonneg_left hk (hp x)]

end DrumProof.Barrier
