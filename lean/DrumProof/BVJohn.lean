-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.ConeResults
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.LongSlab
open Set Metric
open scoped InnerProductSpace

set_option autoImplicit false

variable {d : ℕ}

private theorem john_singular_vector (A : E d →ₗ[ℝ] E d) {i : ℕ} (hi : i < d) :
    ∃ v : E d, ‖v‖ = 1 ∧ ‖A v‖ = A.singularValues i := by
  have h := A.hasEigenvalue_adjoint_comp_self_sq_singularValues (n := i) (by simpa using hi)
  obtain ⟨u,hu⟩ := h.exists_hasEigenvector
  let v := ‖u‖⁻¹ • u
  have hv : ‖v‖ = 1 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu.2)]
  have he : LinearMap.adjoint A (A u) = A.singularValues i ^ 2 • u := hu.apply_eq_smul
  have he' : LinearMap.adjoint A (A v) = A.singularValues i ^ 2 • v := by
    unfold v
    rw [map_smul,map_smul,he,smul_comm]
  refine ⟨v,hv,(sq_eq_sq₀ (norm_nonneg _) (A.singularValues_nonneg i)).mp ?_⟩
  rw [← real_inner_self_eq_norm_sq,← LinearMap.adjoint_inner_right,he',
    real_inner_smul_right,real_inner_self_eq_norm_sq,hv,one_pow,mul_one]

/-- Opposite points of an inscribed ball bound its radius in every axis direction. -/
private theorem john_inradius_le {U : Set (E d)} {x : E d} {T : E d ≃ₗ[ℝ] E d}
    (ho : ∀ y ∈ U, ‖T.symm (y-x)‖ ≤ (d:ℝ)) {v : E d} (hv : ‖v‖ = 1) :
    inradius U ≤ (d:ℝ) * ‖T v‖ := by
  have hp : 0 < ‖T v‖ := by
    rw [norm_pos_iff,map_ne_zero_iff T T.injective,← norm_ne_zero_iff,hv]
    exact one_ne_zero
  refine csSup_le ⟨0,le_rfl,x,by simp⟩ ?_
  rintro r ⟨_,z,hz⟩
  by_contra! hr
  obtain ⟨s,hs,hsr⟩ := exists_between hr
  have hs₀ : 0 < s := lt_of_le_of_lt (by positivity) hs
  let w := (s / ‖T v‖) • T v
  have hw : ‖w‖ = s := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),div_mul_cancel₀ _ hp.ne']
  have hplus : z + w ∈ U := hz (by simpa [mem_ball,dist_eq_norm,hw] using hsr)
  have hminus : z - w ∈ U := hz (by simpa [mem_ball,dist_eq_norm,sub_eq_add_neg,hw] using hsr)
  have h := (norm_sub_le _ _).trans (add_le_add (ho _ hplus) (ho _ hminus))
  have he : (z+w-x) - (z-w-x) = (2:ℝ) • w := by rw [two_smul]; abel
  have hi : ‖T.symm w‖ = s / ‖T v‖ := by
    unfold w
    rw [map_smul,T.symm_apply_apply,norm_smul,Real.norm_of_nonneg (by positivity),hv,mul_one]
  rw [← map_sub,he,map_smul,norm_smul,Real.norm_ofNat,hi] at h
  linarith [(lt_div_iff₀ hp).mpr hs]

/-- The shortest and second longest semiaxes satisfy the John size bounds with C = d. -/
theorem john_sizes {d : ℕ} (hd : 2 ≤ d) (ho : JohnOuter d) : JohnSizes d := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  refine ⟨d,zero_lt_one.trans_le hd',?_⟩
  intro U hU x T hT
  constructor
  · obtain ⟨v,hv,he⟩ := john_singular_vector T.toLinearMap (show d-1 < d by omega)
    rw [← he]
    exact john_inradius_le (ho U hU x T hT) hv
  · obtain ⟨v,hv,he⟩ := john_singular_vector T.toLinearMap (show 1 < d by omega)
    have hx : x ∈ closure U := hT.1 ⟨0,by simp,by simp⟩
    have hy : x + T v ∈ closure U := hT.1 ⟨v,by simp [hv],rfl⟩
    rw [← he]
    refine le_trans ?_ (le_mul_of_one_le_left diam_nonneg hd')
    simpa [diam_closure,dist_eq_norm] using dist_le_diam_of_mem hU.2.2.1.closure hy hx

end DrumProof.LongSlab
