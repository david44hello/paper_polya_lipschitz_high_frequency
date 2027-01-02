-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid
open Module
open scoped InnerProductSpace

/-- H is the ambient transverse space, Y the section and X the packet coefficients.
The packet synthesis map R already includes removal of the two endpoint sets. -/
structure Packets (H Y X : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] where
  T : H →ₗ[ℝ] H
  symm : T.IsSymmetric
  pos (x : H) : 0 ≤ ⟪T x,x⟫_ℝ
  J : Y →ₗ[ℝ] H
  Q : H →ₗ[ℝ] Y
  section_adj (x y) : ⟪Q x,y⟫_ℝ = ⟪x,J y⟫_ℝ
  restrict_bound (x) : ‖Q x‖ ≤ ‖x‖
  R : X →ₗ[ℝ] H
  A : H →ₗ[ℝ] X
  packet_adj (x y) : ⟪R x,y⟫_ℝ = ⟪x,A y⟫_ℝ
  synth (x) : ‖R x‖ ≤ ‖x‖
  analyze (y) : ‖A y‖ ≤ ‖y‖

namespace Packets
variable {H Y X : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (p : Packets H Y X) {ε q r G : ℝ}

def raw : Y →ₗ[ℝ] Y := p.Q.comp (p.T.comp p.J)
def coeff : Y →ₗ[ℝ] X := p.A.comp p.J
def shrink (ε : ℝ) : H →ₗ[ℝ] H := LinearMap.id - ε • p.R.comp p.A
def metric (ε : ℝ) : Y →ₗ[ℝ] Y :=
  (1/2:ℝ) • (p.raw + p.Q.comp ((p.shrink ε).comp (p.T.comp ((p.shrink ε).comp p.J))))

theorem shrink_symm (ε : ℝ) : (p.shrink ε).IsSymmetric := by
  intro x y
  change ⟪x - ε • p.R (p.A x),y⟫_ℝ = ⟪x,y - ε • p.R (p.A y)⟫_ℝ
  rw [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    p.packet_adj,real_inner_comm (p.R _) x,p.packet_adj,real_inner_comm (p.A y)]

theorem raw_eval (v : Y) : ⟪p.raw v,v⟫_ℝ = ⟪p.T (p.J v),p.J v⟫_ℝ :=
  p.section_adj _ v

theorem metric_eval (ε : ℝ) (v : Y) :
    ⟪p.metric ε v,v⟫_ℝ = (⟪p.raw v,v⟫_ℝ +
      ⟪p.T (p.shrink ε (p.J v)),p.shrink ε (p.J v)⟫_ℝ) / 2 := by
  simp only [metric,LinearMap.smul_apply,LinearMap.add_apply,LinearMap.comp_apply,
    real_inner_smul_left,inner_add_left,p.section_adj,p.shrink_symm ε _ _]
  ring

theorem raw_nonneg (v : Y) : 0 ≤ ⟪p.raw v,v⟫_ℝ := (p.raw_eval v).symm ▸ p.pos _

theorem half_raw (ε : ℝ) (v : Y) : ⟪p.raw v,v⟫_ℝ / 2 ≤ ⟪p.metric ε v,v⟫_ℝ := by
  rw [p.metric_eval]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (p.pos _)) (by norm_num)

theorem metric_nonneg (ε : ℝ) (v : Y) : 0 ≤ ⟪p.metric ε v,v⟫_ℝ :=
  (div_nonneg (p.raw_nonneg v) zero_le_two).trans (p.half_raw ε v)

/-- One consequence of the column approximation relative to the free multiplier. -/
def Near (q r : ℝ) := ∀ a, ‖p.T (p.R a) - q • p.R a‖ ≤ r * ‖a‖

theorem columns (hq : 0 < q) (hr : r ≤ q) (he : p.Near q r) (a : X) :
    ‖p.T (p.R a)‖ ≤ 2*q*‖a‖ := by
  have h := norm_sub_norm_le (p.T (p.R a)) (q • p.R a)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hq] at h
  linarith only [h,he a,mul_le_mul_of_nonneg_left (p.synth a) hq.le,
    mul_le_mul_of_nonneg_right hr (norm_nonneg a)]

theorem lower (ε : ℝ) (hq : 0 < q) (hr : r ≤ q) (he : p.Near q r) (v : Y) :
    3/4 * ⟪p.raw v,v⟫_ℝ - ε^2*q*‖p.coeff v‖^2 ≤ ⟪p.metric ε v,v⟫_ℝ := by
  let u := p.J v
  let a := p.coeff v
  let z := p.R a
  have ht : ⟪p.T z,z⟫_ℝ ≤ 2*q*‖a‖^2 := by
    refine (real_inner_le_norm _ _).trans ?_
    rw [sq,← mul_assoc]
    exact mul_le_mul (p.columns hq hr he a) (p.synth a) (norm_nonneg _) (by positivity)
  rw [p.metric_eval,p.raw_eval]
  change 3/4 * ⟪p.T u,u⟫_ℝ - ε^2*q*‖a‖^2 ≤
    (⟪p.T u,u⟫_ℝ+⟪p.T (u-ε • z),u-ε • z⟫_ℝ)/2
  have hp := p.pos (u - (2*ε) • z)
  simp only [map_sub,map_smul,inner_sub_left,inner_sub_right,real_inner_smul_left,
    real_inner_smul_right,p.symm z u,real_inner_comm (p.T u) z] at hp ⊢
  linarith only [hp,mul_le_mul_of_nonneg_left ht (sq_nonneg ε)]

/-- Two packet coefficient maps suffice to annihilate the perturbation. -/
def constraints : Y →ₗ[ℝ] (X × X) := p.coeff.prod (p.A.comp (p.T.comp p.J))

theorem metric_ker (ε : ℝ) {v : Y} (h : p.constraints v = 0) : p.metric ε v = p.raw v := by
  have h₁ : p.A (p.J v) = 0 := congrArg Prod.fst h
  have h₂ : p.A (p.T (p.J v)) = 0 := congrArg Prod.snd h
  simp only [metric,shrink,raw,LinearMap.smul_apply,LinearMap.add_apply,LinearMap.sub_apply,
    LinearMap.comp_apply,LinearMap.id_apply,h₁,h₂,map_zero,smul_zero,sub_zero]
  module

theorem change (hε : 0 < ε) (hε' : ε ≤ 1) (hq : 0 < q) (hr : r ≤ q)
    (he : p.Near q r) (v : Y)
    (hadj : ‖p.A (p.T (p.J v)) - q • p.coeff v‖ ≤ r*G) :
    ‖p.metric ε v - p.raw v‖ ≤ ε * (5*q*‖p.coeff v‖ + r*G) := by
  let u := p.J v
  let a := p.coeff v
  let z := p.T (p.R a)
  have h₁ : ‖p.A (p.T u)‖ ≤ r*G + q*‖a‖ := by
    have ht := norm_sub_norm_le (p.A (p.T u)) (q • a)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hq] at ht
    exact sub_le_iff_le_add.mp (ht.trans hadj)
  have h₂ : ‖z‖ ≤ 2*q*‖a‖ := p.columns hq hr he a
  have h₃ : ‖z + p.R (p.A (p.T u - ε • z))‖ ≤ 5*q*‖a‖ + r*G := by
    have h₄ := norm_sub_le (p.A (p.T u)) (ε • p.A z)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hε] at h₄
    have h₅ := p.synth (p.A (p.T u - ε • z))
    have h₆ := norm_add_le z (p.R (p.A (p.T u - ε • z)))
    rw [map_sub,map_smul] at h₅ h₆ ⊢
    linarith only [h₁,h₂,h₄,h₅,h₆,p.analyze z,
      mul_le_mul_of_nonneg_right hε' (norm_nonneg (p.A z))]
  have heq : p.metric ε v - p.raw v =
      (-(ε/2)) • p.Q (z + p.R (p.A (p.T u - ε • z))) := by
    change (1/2:ℝ) • (p.raw v + p.Q (p.T (u-ε • p.R a) -
      ε • p.R (p.A (p.T (u-ε • p.R a))))) - p.raw v = _
    rw [map_sub,map_smul,map_add,map_sub,map_smul,map_sub,map_smul]
    change (1/2:ℝ) • (p.Q (p.T u) + (p.Q (p.T u) - ε • p.Q z -
      ε • p.Q (p.R (p.A (p.T u - ε • z))))) - p.Q (p.T u) = _
    module
  rw [heq,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos (half_pos hε)]
  exact mul_le_mul (by linarith) ((p.restrict_bound _).trans h₃) (norm_nonneg _) hε.le

end Packets
end DrumProof.Grid
