-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.Isometry
public import DrumProof.LowStretch
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace Planar

def ratio (T : E 2 ≃ₗ[ℝ] E 2) : ℝ :=
  T.toLinearMap.singularValues 0 / T.toLinearMap.singularValues 1

theorem sv_pos (T : E 2 ≃ₗ[ℝ] E 2) {i : ℕ} (hi : i < 2) :
    0 < T.toLinearMap.singularValues i :=
  T.toLinearMap.injective_iff_forall_lt_finrank_singularValues_pos.mp T.injective i
    (by simpa using hi)

theorem axis_norm {e : E 2} (he : ‖e‖ = 1) (L : ℝ) (x : E 2) :
    ‖dilation e L x‖^2 = ‖x‖^2 + (L^2-1) * ⟪x,e⟫_ℝ^2 := by
  rw [dilation_apply,norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,
    he,mul_one,sq_abs]
  ring

theorem plane_quadratic (T : E 2 ≃ₗ[ℝ] E 2) :
    ∃ e : E 2, ‖e‖ = 1 ∧ ∀ x : E 2, ‖T x‖^2 =
      T.toLinearMap.singularValues 1 ^ 2 * ‖x‖^2 +
       (T.toLinearMap.singularValues 0 ^ 2 - T.toLinearMap.singularValues 1 ^ 2) *
         ⟪x,e⟫_ℝ^2 := by
  let A := T.toLinearMap
  let B := (LinearMap.adjoint A).comp A
  have hB : B.IsSymmetric := A.isSymmetric_adjoint_comp_self
  have hd : Module.finrank ℝ (E 2) = 2 := by simp
  let b := hB.eigenvectorBasis hd
  have hdm (i : Fin 2) : B (b i) = A.singularValues i ^ 2 • b i := by
    rw [A.sq_singularValues_fin hd i]
    exact hB.apply_eigenvectorBasis hd i
  refine ⟨b 0,b.orthonormal.1 _,?_⟩
  intro x
  have hdg (i : Fin 2) : ⟪b i,B x⟫_ℝ = A.singularValues i ^ 2 * ⟪x,b i⟫_ℝ := by
    rw [← hB (b i) x,hdm,real_inner_smul_left,real_inner_comm x]
  have hsum := b.sum_inner_mul_inner x (B x)
  simp_rw [hdg] at hsum
  have hnorm : ⟪x,B x⟫_ℝ = ‖T x‖^2 := by
    change ⟪x,LinearMap.adjoint A (A x)⟫_ℝ = _
    rw [LinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
    rfl
  rw [hnorm,Fin.sum_univ_two] at hsum
  rw [← hsum,← b.sum_sq_inner_left x,Fin.sum_univ_two]
  change ⟪x,b 0⟫_ℝ * (A.singularValues 0 ^ 2 * ⟪x,b 0⟫_ℝ) +
    ⟪x,b 1⟫_ℝ * (A.singularValues 1 ^ 2 * ⟪x,b 1⟫_ℝ) =
    A.singularValues 1 ^ 2 * _ + (A.singularValues 0 ^ 2 - A.singularValues 1 ^ 2) * _
  ring

/-- Every invertible planar map is an axial dilation, a positive scalar and an isometry. -/
theorem decompose (T : E 2 ≃ₗ[ℝ] E 2) :
    ∃ e : E 2, ‖e‖ = 1 ∧ ∃ r : ℝ, 0 < r ∧ ∃ O : E 2 ≃ₗᵢ[ℝ] E 2,
      ∀ x, T x = O (r • dilation e (ratio T) x) := by
  obtain ⟨e,he,hq⟩ := plane_quadratic T
  let r := T.toLinearMap.singularValues 1
  have hr : 0 < r := sv_pos T (by decide)
  let S := r • dilation e (ratio T)
  have hs (x : E 2) : ‖S x‖ = ‖T x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [hq]
    change ‖r • dilation e (ratio T) x‖ ^ 2 = _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,mul_pow,axis_norm he]
    change r^2 * (‖x‖^2 + ((T.toLinearMap.singularValues 0 / r)^2-1)*⟪x,e⟫_ℝ^2) =
      r^2 * ‖x‖^2 + (T.toLinearMap.singularValues 0^2 - r^2) * ⟪x,e⟫_ℝ^2
    field_simp
  let J : E 2 →ₗᵢ[ℝ] E 2 :=
    { toLinearMap := S.comp T.symm.toLinearMap
      norm_map' := fun x => by
        change ‖S (T.symm x)‖ = _
        rw [hs,T.apply_symm_apply] }
  have hj := LinearMap.surjective_of_injective (f := J.toLinearMap) J.injective
  let O := LinearIsometryEquiv.ofSurjective J hj
  refine ⟨e,he,r,hr,O.symm,?_⟩
  intro x
  apply O.injective
  rw [O.apply_symm_apply]
  change S (T.symm (T x)) = _
  rw [T.symm_apply_apply]
  rfl

def AxialPlane (U : Set (E 2)) : Prop :=
  ∃ R : ℝ, 0 < R ∧ ∀ e : E 2, ‖e‖ = 1 → ∀ L : ℝ, R ≤ L → StrictPolya (stretch U e L)

theorem map_of_axial {U : Set (E 2)} (h : AxialPlane U) :
    ∃ R : ℝ, 0 < R ∧ ∀ T : E 2 ≃ₗ[ℝ] E 2, R ≤ ratio T → StrictPolya (T '' U) := by
  obtain ⟨R,hR,h⟩ := h
  refine ⟨R,hR,?_⟩
  intro T hT
  obtain ⟨e,he,r,hr,O,hO⟩ := decompose T
  have hh := ((h e he (ratio T) hT).dilate hr).orthogonal O
  have hset : T '' U = O '' dilateSet r (stretch U e (ratio T)) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      refine ⟨r • dilation e (ratio T) y,?_,(hO y).symm⟩
      change r⁻¹ • r • dilation e (ratio T) y ∈ stretch U e (ratio T)
      rw [inv_smul_smul₀ hr.ne']
      exact ⟨y,hy,rfl⟩
    rintro ⟨y,⟨z,hz,hzy⟩,rfl⟩
    change dilation e (ratio T) z = r⁻¹ • y at hzy
    exact ⟨z,hz,by rw [hO,hzy,smul_inv_smul₀ hr.ne']⟩
  rwa [hset]

end Planar
end DrumProof
