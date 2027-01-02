-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.KineticTrace
public import DrumProof.SectionData
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid
open Module Projection Phase ProjectionLoss
open scoped InnerProductSpace

namespace Packets
variable {H Y X : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (p : Packets H Y X) {ε γ : ℝ} {N : Y →ₗ[ℝ] Y}

def packetTerm : Y →ₗ[ℝ] Y := p.Q.comp (p.R.comp p.coeff)

def kinetic (ε γ : ℝ) (N : Y →ₗ[ℝ] Y) : Y →ₗ[ℝ] Y :=
  γ • N + (ε/100) • p.packetTerm

theorem metric_symm (ε : ℝ) : (p.metric ε).IsSymmetric := by
  intro x y
  rw [real_inner_comm (p.metric ε y) x,p.metric_pair,p.metric_pair,
    p.symm (p.J x),p.symm (p.shrink ε (p.J x)),real_inner_comm (p.T (p.J y)),
    real_inner_comm (p.T (p.shrink ε (p.J y)))]

theorem packet_pair (v w : Y) : ⟪p.packetTerm v,w⟫_ℝ = ⟪p.coeff v,p.coeff w⟫_ℝ :=
  (p.section_adj _ _).trans (p.packet_adj _ _)

theorem kinetic_symm (ε γ : ℝ) (hs : N.IsSymmetric) :
    (p.kinetic ε γ N).IsSymmetric := by
  intro x y
  rw [real_inner_comm (p.kinetic ε γ N y) x]
  simp only [kinetic,LinearMap.add_apply,LinearMap.smul_apply,inner_add_left,
    real_inner_smul_left,p.packet_pair]
  rw [hs x,real_inner_comm (N y),real_inner_comm (p.coeff y)]

theorem kinetic_bounds (he : 0 < ε) (he' : ε ≤ 1/8) (hg : 0 < γ) (hg' : γ ≤ 1/8)
    (hn : ∀ v, 0 ≤ ⟪N v,v⟫_ℝ) (hc : ∀ v, ‖N v‖ ≤ ‖v‖) (x : Y) :
    0 ≤ ⟪p.kinetic ε γ N x,x⟫_ℝ ∧ ⟪p.kinetic ε γ N x,x⟫_ℝ ≤ 1/2 * ‖x‖^2 := by
  have h₁ : ⟪N x,x⟫_ℝ ≤ ‖x‖^2 :=
    (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right (hc x) (norm_nonneg _)).trans_eq
      (sq _).symm)
  have h₂ : ‖p.coeff x‖^2 ≤ ‖x‖^2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((p.analyze _).trans (p.extension_bound _)) 2
  simp only [kinetic,LinearMap.add_apply,LinearMap.smul_apply,inner_add_left,
    real_inner_smul_left,p.packet_pair,real_inner_self_eq_norm_sq]
  constructor
  · exact add_nonneg (mul_nonneg hg.le (hn _)) (by positivity)
  linarith only [mul_le_mul_of_nonneg_left h₁ hg.le,
    mul_le_mul_of_nonneg_left h₂ he.le,
    mul_le_mul_of_nonneg_right (show γ + ε/100 ≤ 1/2 by linarith) (sq_nonneg ‖x‖)]

end Packets
namespace SectionData
variable {ε q r γ k : ℝ} {n : ℕ} (u : SectionData ε q r k n)

theorem weight_sum :
    HasSum (fun i => ⟪kineticWeight (u.p.kinetic ε γ u.N) (u.p.metric ε (u.b i)),u.b i⟫_ℝ)
      (u.speedBase γ) := by
  obtain ⟨_,hs,_⟩ := u.p.band_trace u.estimates.eps u.estimates.eps_le u.contraction
    u.b u.e u.N u.band u.bandTrace
  have ht := u.p.trace_change ε u.b u.e u.base
  have hp := u.p.packet_cost ε u.b u.e
  have h := ht.summable.hasSum.add
    ((hs.summable.hasSum.mul_left (2*γ)).add (hp.summable.hasSum.mul_left (2*(ε/100))))
  convert h using 1
  · funext i
    let v := u.b i
    let B := u.p.metric ε
    change ⟪B v + (2:ℝ) • (γ • u.N (B v) + (ε/100) • u.p.packetTerm (B v)),v⟫_ℝ =
      ⟪B v,v⟫_ℝ + (2*γ*⟪u.N (B v),v⟫_ℝ + 2*(ε/100)*⟪B (u.p.packetTerm v),v⟫_ℝ)
    have he : ⟪B (u.p.packetTerm v),v⟫_ℝ = ⟪u.p.packetTerm (B v),v⟫_ℝ := by
      rw [show B = u.p.metric ε from rfl,u.p.metric_symm ε,u.p.packet_pair,u.p.packet_pair,
        real_inner_comm (u.p.coeff (u.p.metric ε v))]
    rw [he,inner_add_left,real_inner_smul_left,inner_add_left,real_inner_smul_left,
      real_inner_smul_left]
    ring
  unfold speedBase Packets.localTrace
  ring

theorem finite_weight (hε : ε ≤ 1/8) (hg : 0 < γ) (hg' : γ ≤ 1/8)
    (hn : ∀ v, 0 ≤ ⟪u.N v,v⟫_ℝ) (hs : u.N.IsSymmetric)
    (he : ∀ i, ∃ m : ℝ, 0 ≤ m ∧ u.p.metric ε (u.b i) = m • u.b i)
    (hj : ∀ x, u.J x - compression u.U (u.p.kinetic ε γ u.N) (u.J x) = x) :
    LinearMap.trace ℝ u.U (u.J.comp (repaired u.U (u.p.metric ε) u.ρ)) ≤
      u.speedBase γ + 6*u.ρ*finrank ℝ u.U := by
  have h := u.p.kinetic_bounds u.estimates.eps hε hg hg' hn u.band
  exact kinetic_trace_bound u.b he (u.p.metric_symm ε) (u.p.metric_nonneg ε)
    (u.p.kinetic_symm _ _ hs) (fun x => (h x).1) (fun x => (h x).2)
    u.weight_sum u.regularization u.loss u.J hj

/-- Matrix of the metric in the coordinates which diagonalize the normalized defect.
The metric change for the kinetic term is incorporated in the inverse J. -/
def metricMatrix : Mat n :=
  let b := Basis.ofEquivFun u.defect.coords
  (LinearMap.toMatrix b b (u.J.comp (repaired u.U (u.p.metric ε) u.ρ))).map Complex.ofReal

theorem metricMatrix_trace : (Matrix.trace u.metricMatrix).re =
    LinearMap.trace ℝ u.U (u.J.comp (repaired u.U (u.p.metric ε) u.ρ)) := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (Basis.ofEquivFun u.defect.coords)]
  unfold metricMatrix
  simp [Matrix.trace,Complex.re_sum]

/-- Properties of the unmodified band and the coordinates of the finite compression. -/
structure Coordinates (γ : ℝ) : Prop where
  nonneg : ∀ v, 0 ≤ ⟪u.N v,v⟫_ℝ
  symmetric : u.N.IsSymmetric
  diagonal : ∀ i, ∃ m : ℝ, 0 ≤ m ∧ u.p.metric ε (u.b i) = m • u.b i
  inverse : ∀ x, u.J x - compression u.U (u.p.kinetic ε γ u.N) (u.J x) = x

theorem lower_of_coordinates (h : u.Coordinates γ) (hε : ε ≤ 1/8) (hg : 0 < γ) (hg' : γ ≤ 1/8)
    (x : u.U) : ⟪x,x⟫_ℝ ≤ ⟪u.J x,x⟫_ℝ := by
  have hw := u.p.kinetic_bounds u.estimates.eps hε hg hg' h.nonneg u.band
  exact (inverse_bounds (u.p.kinetic_symm _ _ h.symmetric) (fun y => (hw y).1)
    (fun y => (hw y).2) u.J h.inverse x).1

theorem coordinate_cost (h : u.Coordinates γ) (hε : ε ≤ 1/8) (hg : 0 < γ) (hg' : γ ≤ 1/8) :
    (Matrix.trace u.metricMatrix).re ≤ u.speedBase γ + 6*u.ρ*finrank ℝ u.U := by
  rw [u.metricMatrix_trace]
  exact u.finite_weight hε hg hg' h.nonneg h.symmetric h.diagonal h.inverse

end SectionData
end DrumProof.Grid
