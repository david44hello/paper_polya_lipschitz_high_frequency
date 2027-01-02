-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.PacketMetric
public import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid
open Module
open scoped InnerProductSpace

variable {H Y X : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {ι κ : Type} [Fintype ι]

/-- Cyclicity when the factor through X has finite rank. Y may be infinite. -/
theorem packet_cycle (b : HilbertBasis κ ℝ Y) (e : OrthonormalBasis ι ℝ X)
    (R A : X →ₗ[ℝ] Y) (B : Y →ₗ[ℝ] X) (hadj : ∀ x y, ⟪R x,y⟫_ℝ = ⟪x,B y⟫_ℝ) :
    HasSum (fun i => ⟪A (B (b i)),b i⟫_ℝ) (∑ j, ⟪A (e j),R (e j)⟫_ℝ) := by
  have hs : HasSum (fun i => ∑ j, ⟪A (e j),b i⟫_ℝ * ⟪b i,R (e j)⟫_ℝ)
      (∑ j, ⟪A (e j),R (e j)⟫_ℝ) :=
    hasSum_sum fun j _ => b.hasSum_inner_mul_inner _ _
  convert hs using 1
  funext i
  rw [← e.sum_repr' (B (b i)),map_sum,sum_inner]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul,real_inner_smul_left,real_inner_comm (R _) (b i),hadj,mul_comm]

namespace Packets
variable (p : Packets H Y X) (ε : ℝ)

def ambientProjection : H →ₗ[ℝ] H := p.R.comp p.A

theorem projection_symm (x y) : ⟪p.ambientProjection x,y⟫_ℝ = ⟪x,p.ambientProjection y⟫_ℝ := by
  unfold ambientProjection
  rw [LinearMap.comp_apply,LinearMap.comp_apply,p.packet_adj,real_inner_comm (p.R _) x,
    p.packet_adj,real_inner_comm (p.A y)]

theorem trace_expansion (v : Y) :
    ⟪p.metric ε v,v⟫_ℝ = ⟪p.raw v,v⟫_ℝ -
      ε * ⟪p.Q (p.T (p.R (p.coeff v))),v⟫_ℝ +
      ε^2/2 * ⟪p.Q (p.ambientProjection (p.T (p.R (p.coeff v)))),v⟫_ℝ := by
  rw [p.metric_eval,p.raw_eval,p.section_adj,p.section_adj,p.projection_symm]
  let u := p.J v
  let z := p.ambientProjection u
  change (⟪p.T u,u⟫_ℝ + ⟪p.T (u - ε • z),u - ε • z⟫_ℝ)/2 =
    ⟪p.T u,u⟫_ℝ - ε * ⟪p.T z,u⟫_ℝ + ε^2/2 * ⟪p.T z,z⟫_ℝ
  simp only [map_sub,map_smul,inner_sub_left,inner_sub_right,real_inner_smul_left,
    real_inner_smul_right,p.symm z u,real_inner_comm (p.T u) z]
  ring

/-- Trace change of a single coefficient, without any support restriction. -/
def delta (x : X) :=
    -ε * ⟪p.T (p.R x),p.J (p.Q (p.R x))⟫_ℝ +
    ε^2/2 * ⟪p.T (p.R x),p.ambientProjection (p.J (p.Q (p.R x)))⟫_ℝ

theorem trace_change (b : HilbertBasis κ ℝ Y) (e : OrthonormalBasis ι ℝ X)
    {t : ℝ} (h : HasSum (fun i => ⟪p.raw (b i),b i⟫_ℝ) t) :
    HasSum (fun i => ⟪p.metric ε (b i),b i⟫_ℝ) (t + ∑ j, p.delta ε (e j)) := by
  let R := p.Q.comp p.R
  let A := p.Q.comp (p.T.comp p.R)
  let B := p.Q.comp (p.ambientProjection.comp (p.T.comp p.R))
  have hadj (x y) : ⟪R x,y⟫_ℝ = ⟪x,p.coeff y⟫_ℝ := by
    rw [show R x = p.Q (p.R x) from rfl,p.section_adj,p.packet_adj]; rfl
  have h₁ := (packet_cycle b e R A p.coeff hadj).mul_left (-ε)
  have h₂ := (packet_cycle b e R B p.coeff hadj).mul_left (ε^2/2)
  convert h.add (h₁.add h₂) using 1
  · funext i
    rw [p.trace_expansion]
    change _ = ⟪p.raw (b i),b i⟫_ℝ +
      (-ε * ⟪p.Q (p.T (p.R (p.coeff (b i)))),b i⟫_ℝ +
       ε^2/2 * ⟪p.Q (p.ambientProjection (p.T (p.R (p.coeff (b i))))),b i⟫_ℝ)
    ring
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [delta,A,B,R,LinearMap.comp_apply,p.section_adj,p.projection_symm]

theorem packet_cost (b : HilbertBasis κ ℝ Y) (e : OrthonormalBasis ι ℝ X) :
    HasSum (fun i => ⟪p.metric ε (p.Q (p.R (p.coeff (b i)))),b i⟫_ℝ)
      (∑ j, ⟪p.metric ε (p.Q (p.R (e j))),p.Q (p.R (e j))⟫_ℝ) := by
  exact packet_cycle b e (p.Q.comp p.R) ((p.metric ε).comp (p.Q.comp p.R)) p.coeff
    (fun x y => (p.section_adj _ _).trans (p.packet_adj _ _))

end Packets
end DrumProof.Grid
