-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.CompressedTrace
public import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Phase
open Module InverseCost ProjectionLoss
open scoped InnerProductSpace

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {C B : Y →ₗ[ℝ] Y} {U : Submodule ℝ Y} [FiniteDimensional ℝ U]

def kineticWeight (C : Y →ₗ[ℝ] Y) := LinearMap.id + (2:ℝ) • C
def compression (U : Submodule ℝ Y) [FiniteDimensional ℝ U] (C : Y →ₗ[ℝ] Y) :=
  U.orthogonalProjectionOnto.toLinearMap.comp (C.comp U.subtype)

theorem weight_symm (hs : C.IsSymmetric) : (kineticWeight C).IsSymmetric := by
  intro x y
  change ⟪x + (2:ℝ) • C x,y⟫_ℝ = ⟪x,y + (2:ℝ) • C y⟫_ℝ
  rw [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,hs]

theorem weight_value (C : Y →ₗ[ℝ] Y) (x : Y) :
    ⟪kineticWeight C x,x⟫_ℝ = ‖x‖^2 + 2*⟪C x,x⟫_ℝ := by
  change ⟪x + (2:ℝ) • C x,x⟫_ℝ = _
  rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq]

theorem weight_norm (hs : C.IsSymmetric) (hp : ∀ x, 0 ≤ ⟪C x,x⟫_ℝ)
    (hh : ∀ x, ⟪C x,x⟫_ℝ ≤ 1/2 * ‖x‖^2) (x : Y) : ‖kineticWeight C x‖ ≤ 2*‖x‖ := by
  have ht := hp (x - (2:ℝ) • C x)
  simp only [map_sub,map_smul,inner_sub_left,inner_sub_right,real_inner_smul_left,
    real_inner_smul_right,hs (C x) x,real_inner_self_eq_norm_sq] at ht
  have hx : 2*‖C x‖ ≤ ‖x‖ := by
    nlinarith only [ht,hh x,hh (C x),norm_nonneg x,norm_nonneg (C x)]
  refine (norm_add_le x ((2:ℝ) • C x)).trans ?_
  rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  linarith

theorem compression_pair (U : Submodule ℝ Y) [FiniteDimensional ℝ U]
    (C : Y →ₗ[ℝ] Y) (x y : U) : ⟪compression U C x,y⟫_ℝ = ⟪C x,(y:Y)⟫_ℝ := by
  change ⟪U.orthogonalProjectionOnto (C x),y⟫_ℝ = _
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]

theorem compression_symm (U : Submodule ℝ Y) [FiniteDimensional ℝ U]
    (hs : C.IsSymmetric) : (compression U C).IsSymmetric := by
  intro x y
  rw [real_inner_comm (compression U C y) x,compression_pair,compression_pair,hs,real_inner_comm]

theorem inverse_bounds (hs : C.IsSymmetric) (hp : ∀ x, 0 ≤ ⟪C x,x⟫_ℝ)
    (hh : ∀ x, ⟪C x,x⟫_ℝ ≤ 1/2 * ‖x‖^2)
    (J : U →ₗ[ℝ] U) (hj : ∀ x, J x - compression U C (J x) = x) (x : U) :
    ⟪x,x⟫_ℝ ≤ ⟪J x,x⟫_ℝ ∧ ⟪J x,x⟫_ℝ ≤ ⟪kineticWeight C (x:Y),(x:Y)⟫_ℝ := by
  have h := kineticCorrection_inner_bounds (compression U C) J (compression_symm U hs)
    (fun y => (compression_pair U C y y).symm ▸ hp y)
    (fun y => by rw [compression_pair]; exact hh _) hj x
  rw [weight_value,← compression_pair U C x x]
  rw [show ‖(x:Y)‖ = ‖x‖ from rfl,← real_inner_self_eq_norm_sq]
  exact h

theorem repaired_symm (U : Submodule ℝ Y) [FiniteDimensional ℝ U]
    (hb : B.IsSymmetric) (ρ : ℝ) : (repaired U B ρ).IsSymmetric := by
  intro x y
  change ⟪compression U B x + ρ • x,y⟫_ℝ = ⟪x,compression U B y + ρ • y⟫_ℝ
  rw [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    compression_symm U hb]

theorem repaired_nonneg (U : Submodule ℝ Y) [FiniteDimensional ℝ U]
    (hb : ∀ y, 0 ≤ ⟪B y,y⟫_ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (x : U) :
    0 ≤ ⟪repaired U B ρ x,x⟫_ℝ :=
  (hb x).trans (inner_le_repaired B hρ x.property)

/-- The kinetic trace estimate on an arbitrary finite enlargement. Diagonalization
takes place after compression. Only a bound on the omitted component is used. -/
theorem kinetic_trace_bound {κ : Type} (b : HilbertBasis κ ℝ Y)
    (he : ∀ i, ∃ m : ℝ, 0 ≤ m ∧ B (b i) = m • b i)
    (hb : B.IsSymmetric) (hb' : ∀ y, 0 ≤ ⟪B y,y⟫_ℝ)
    (hs : C.IsSymmetric) (hp : ∀ x, 0 ≤ ⟪C x,x⟫_ℝ)
    (hh : ∀ x, ⟪C x,x⟫_ℝ ≤ 1/2 * ‖x‖^2)
    {t : ℝ} (ht : HasSum (fun i => ⟪kineticWeight C (B (b i)),b i⟫_ℝ) t)
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hloss : ∀ x ∈ U, ‖B x - U.starProjection (B x)‖ ≤ ρ * ‖x‖)
    (J : U →ₗ[ℝ] U) (hj : ∀ x, J x - compression U C (J x) = x) :
    LinearMap.trace ℝ U (J.comp (repaired U B ρ)) ≤ t + 6*ρ*finrank ℝ U := by
  have hh' := repaired_symm U hb ρ
  let e := hh'.eigenvectorBasis rfl
  have hw (y : Y) : 0 ≤ ⟪kineticWeight C y,y⟫_ℝ := by
    rw [weight_value]
    exact add_nonneg (sq_nonneg _) (mul_nonneg zero_le_two (hp _))
  rw [LinearMap.trace_eq_sum_inner _ e]
  refine le_trans (Finset.sum_le_sum ?_)
    (compressed_trace B (kineticWeight C) U hb (weight_symm hs) hw (weight_norm hs hp hh)
      b he ht e hρ hloss)
  intro i _
  have hd : repaired U B ρ (e i) = hh'.eigenvalues rfl i • e i :=
    hh'.apply_eigenvectorBasis rfl i
  have hm := repaired_nonneg U hb' hρ (e i)
  rw [hd,real_inner_smul_left,real_inner_self_eq_norm_sq,e.orthonormal.1 i,one_pow,mul_one] at hm
  rw [LinearMap.comp_apply,hd,map_smul,Submodule.coe_smul_of_tower,map_smul,
    real_inner_smul_left,real_inner_smul_right,real_inner_comm (J (e i))]
  exact mul_le_mul_of_nonneg_left (inverse_bounds hs hp hh J hj (e i)).2 hm

end DrumProof.Phase
