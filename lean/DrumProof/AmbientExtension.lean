-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.CoverProjection
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Barrier
open Module
open scoped InnerProductSpace

variable {D H : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- R is the positive square root of the free comparison metric. J extends by zero,
and Q restricts to the original section. -/
structure Compression (D H : Type) [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  R : H →ₗ[ℝ] H
  J : D →ₗ[ℝ] H
  Q : H →ₗ[ℝ] D
  symm : R.IsSymmetric
  contract (x) : ‖R x‖ ≤ ‖x‖
  adj (x y) : ⟪Q x,y⟫_ℝ = ⟪x,J y⟫_ℝ
  restriction (x) : ‖Q x‖ ≤ ‖x‖
  left (x) : Q (J x) = x

namespace Compression
variable (p : Compression D H) (W : Submodule ℝ H) [FiniteDimensional ℝ W]
    (C : D →ₗ[ℝ] D) (B : D →ₗ[ℝ] D) {a : ℝ}

def free : H →ₗ[ℝ] H := p.R.comp p.R
def cut (T : H →ₗ[ℝ] H) : D →ₗ[ℝ] D := p.Q.comp (T.comp p.J)
def part : H →ₗ[ℝ] H := p.R.comp (W.starProjection.toLinearMap.comp p.R)
def localPart : D →ₗ[ℝ] D := p.cut (p.part W)
def adjust : D →ₗ[ℝ] D := p.localPart W - C
def extend (a : ℝ) : H →ₗ[ℝ] H := p.free - (1-a) • p.part W + p.J.comp ((p.adjust W C).comp p.Q)

theorem norm_ext (x : D) : ‖p.J x‖ = ‖x‖ := by
  have h := p.adj (p.J x) x
  rw [p.left,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h.symm

theorem cut_pair (T : H →ₗ[ℝ] H) (x y) : ⟪p.cut T x,y⟫_ℝ = ⟪T (p.J x),p.J y⟫_ℝ :=
  p.adj _ _

theorem cut_symm {T : H →ₗ[ℝ] H} (hs : T.IsSymmetric) : (p.cut T).IsSymmetric := by
  intro x y
  rw [real_inner_comm (p.cut T y),p.cut_pair,p.cut_pair,hs,real_inner_comm]

theorem free_symm : p.free.IsSymmetric := by
  intro x y
  change ⟪p.R (p.R x),y⟫_ℝ = ⟪x,p.R (p.R y)⟫_ℝ
  rw [p.symm,p.symm x]

theorem free_value (x : H) : ⟪p.free x,x⟫_ℝ = ‖p.R x‖^2 := by
  change ⟪p.R (p.R x),x⟫_ℝ = _
  rw [p.symm,real_inner_self_eq_norm_sq]

theorem part_pair (x y : H) :
    ⟪p.part W x,y⟫_ℝ = ⟪W.starProjection (p.R x),W.starProjection (p.R y)⟫_ℝ := by
  change ⟪p.R (W.starProjection (p.R x)),y⟫_ℝ = _
  rw [p.symm,← W.inner_starProjection_left_eq_right (W.starProjection _),
    W.starProjection_eq_self_iff.mpr (W.starProjection_apply_mem _)]

theorem part_symm : (p.part W).IsSymmetric := by
  intro x y
  rw [real_inner_comm (p.part W y),p.part_pair,p.part_pair,real_inner_comm]

theorem part_le (x : H) : 0 ≤ ⟪p.part W x,x⟫_ℝ ∧ ⟪p.part W x,x⟫_ℝ ≤ ⟪p.free x,x⟫_ℝ := by
  rw [p.part_pair,real_inner_self_eq_norm_sq,p.free_value]
  exact ⟨sq_nonneg _,pow_le_pow_left₀ (norm_nonneg _) (W.norm_starProjection_apply_le _) 2⟩

theorem local_bounds (x : D) :
    0 ≤ ⟪p.localPart W x,x⟫_ℝ ∧ ⟪p.localPart W x,x⟫_ℝ ≤ ‖x‖^2 := by
  rw [localPart,cut_pair]
  obtain ⟨h₁,h₂⟩ := p.part_le W (p.J x)
  rw [p.free_value] at h₂
  exact ⟨h₁,h₂.trans (pow_le_pow_left₀ (norm_nonneg _) ((p.contract _).trans_eq (p.norm_ext _)) 2)⟩

theorem extend_pair (a : ℝ) (x y : H) :
    ⟪p.extend W C a x,y⟫_ℝ = ⟪p.free x,y⟫_ℝ - (1-a)*⟪p.part W x,y⟫_ℝ +
      ⟪p.adjust W C (p.Q x),p.Q y⟫_ℝ := by
  change ⟪p.free x - (1-a) • p.part W x + p.J (p.adjust W C (p.Q x)),y⟫_ℝ = _
  rw [inner_add_left,inner_sub_left,real_inner_smul_left,
    real_inner_comm y (p.J _),← p.adj,real_inner_comm (p.adjust W C _)]

theorem extend_symm (hc : C.IsSymmetric) (a : ℝ) : (p.extend W C a).IsSymmetric := by
  have hadj : (p.adjust W C).IsSymmetric := by
    intro x y
    rw [adjust,LinearMap.sub_apply,LinearMap.sub_apply,inner_sub_left,inner_sub_right,
      hc,localPart,p.cut_symm (p.part_symm W)]
  intro x y
  rw [real_inner_comm (p.extend W C a y),p.extend_pair,p.extend_pair,
    p.free_symm,p.part_symm W,hadj,real_inner_comm (p.free y),real_inner_comm (p.part W y),
    real_inner_comm (p.adjust W C (p.Q y))]

theorem cut_extend (a : ℝ) :
    p.cut (p.extend W (p.cut p.free - B) a) = B + a • p.localPart W := by
  ext x
  simp only [extend,cut,adjust,localPart,LinearMap.comp_apply,LinearMap.add_apply,
    LinearMap.sub_apply,LinearMap.smul_apply,map_add,map_sub,map_smul,p.left]
  module

theorem extend_bound (ha' : a ≤ 1)
    (hcover : ∀ x, ⟪C x,x⟫_ℝ ≤ ⟪p.localPart W x,x⟫_ℝ)
    (hcap : ∀ x, ⟪p.cut p.free x,x⟫_ℝ - ⟪C x,x⟫_ℝ ≤ 2 * ‖x‖^2) (x : H) :
    a * ⟪p.free x,x⟫_ℝ ≤ ⟪p.extend W C a x,x⟫_ℝ ∧
      ⟪p.extend W C a x,x⟫_ℝ ≤ 3*‖x‖^2 := by
  have hu := (p.part_le W (p.J (p.Q x))).2
  rw [← p.cut_pair,← p.cut_pair] at hu
  have hv : ⟪p.free x,x⟫_ℝ ≤ ‖x‖^2 := by
    rw [p.free_value]
    exact pow_le_pow_left₀ (norm_nonneg _) (p.contract _) 2
  rw [p.extend_pair,adjust,LinearMap.sub_apply,inner_sub_left,localPart]
  have hs := hcover (p.Q x)
  rw [localPart] at hs
  constructor
  · linarith only [hs,mul_le_mul_of_nonneg_left (p.part_le W x).2 (sub_nonneg.mpr ha')]
  linarith only [hu,hv,hcap (p.Q x),pow_le_pow_left₀ (norm_nonneg _) (p.restriction x) 2,
    mul_nonneg (sub_nonneg.mpr ha') (p.part_le W x).1]

end Compression
end DrumProof.Barrier
