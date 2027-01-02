-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.PacketPotential
public import DrumProof.Sampling
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid
open Module Projection Phase ProjectionLoss MeasureTheory Set Real
open scoped InnerProductSpace

/-- A real inner product space used for the variable sections and Fourier images. -/
structure Space where
  carrier : Type
  [group : NormedAddCommGroup carrier]
  [inner : InnerProductSpace ℝ carrier]

attribute [instance] Space.group Space.inner

/-- Comparison operators on a representative section. The ambient space is H, the
section space Y. X represents just the active coefficients and Z the conditions.
These data are independent of the finite-dimensional enlargement. -/
structure SectionBase (ε q r : ℝ) where
  H : Space
  Y : Space
  X : Space
  F : Space
  W : Space
  [finiteX : FiniteDimensional ℝ X.carrier]
  p : Packets H.carrier Y.carrier X.carrier
  domain : Submodule ℝ Y.carrier
  L : Y.carrier → ℝ
  G : Y.carrier → ℝ
  Z : ℕ
  D : Y.carrier →ₗ[ℝ] (Fin Z → ℝ)
  estimates : p.Estimates domain L G D ε q r
  contraction : ∀ u, ‖p.T u‖ ≤ ‖u‖
  κ : Type
  b : HilbertBasis κ ℝ Y.carrier
  ι : Type
  [finite : Fintype ι]
  e : OrthonormalBasis ι ℝ X.carrier
  bad : Finset ι
  normal : ∀ i, p.A (p.R (e i)) = e i
  support : ∀ i ∉ bad, p.J (p.Q (p.R (e i))) = p.R (e i)
  t : ℝ
  w : ℝ
  base : HasSum (fun i => ⟪p.raw (b i),b i⟫_ℝ) t
  N : Y.carrier →ₗ[ℝ] Y.carrier
  band : ∀ v, ‖N v‖ ≤ ‖v‖
  bandTrace : HasSum (fun i => ⟪N (p.raw (b i)),b i⟫_ℝ) w
  finiteIndex : ∀ s : ℝ, 0 < s → ∃ m, IndexLE domain L p.raw s m
  integrableIndex : IntegrableOn (fun s => (shifted domain L p.raw s : ℝ)) (Ioi 0)
  P : Y.carrier →ₗ[ℝ] F.carrier
  R : Y.carrier →ₗ[ℝ] W.carrier
  factor : ∀ v, ‖P v‖^2 = ⟪p.raw v,v⟫_ℝ
  c : ℝ
  restriction : LowBand.TraceBound domain P R c

attribute [instance] SectionBase.finiteX SectionBase.finite

/-- Enlarged coordinates. The coefficient k includes the factor three from the
frequency split. -/
structure SectionData (ε q r k : ℝ) (n : ℕ) extends SectionBase ε q r where
  U : Submodule ℝ Y.carrier
  [finiteU : FiniteDimensional ℝ U]
  sub : U ≤ domain
  ρ : ℝ
  regularization : 0 ≤ ρ
  loss : ∀ x ∈ U, ‖p.metric ε x - U.starProjection (p.metric ε x)‖ ≤ ρ * ‖x‖
  J : U →ₗ[ℝ] U
  defect : Pencil (fun x : U =>
      ⟪J (repaired U (p.metric ε) ρ x),repaired U (p.metric ε) ρ x⟫_ℝ -
        p.adjusted ε L x - k*‖R x‖^2)
      (fun x : U => ⟪repaired U (p.metric ε) ρ x,x⟫_ℝ) (Fin n)
  potential : Pencil (fun x : U => -(k*‖R x‖^2))
      (fun x : U => ⟪repaired U (p.metric ε) ρ x,x⟫_ℝ) (Fin n)

attribute [instance] SectionData.finiteU
namespace SectionData
variable {n : ℕ} {ε q r k γ : ℝ} (u : SectionData ε q r k n)

def speedBase (γ : ℝ) :=
  u.p.localTrace ε u.b + 2*γ*(∑' i, ⟪u.N (u.p.metric ε (u.b i)),u.b i⟫_ℝ)

def tail := ∫ s in Ioi (0:ℝ), (shifted u.domain u.L u.p.raw s : ℝ)

theorem speed (hε : ε ≤ 1/8) (hq : q ≤ 1/2) (hr : r ≤ q/4) (hγ : 0 < γ)
    (hk : 0 ≤ k) (hl : ∀ x, ⟪x,x⟫_ℝ ≤ ⟪u.J x,x⟫_ℝ) :
    u.speedBase γ + (Matrix.trace (correction u.defect)).re ≤
      u.t - netGain ε q r γ * finrank ℝ u.X.carrier + u.bad.card + 2*γ*u.w +
      6*u.tail + 4*u.Z + 4*k*u.c := by
  have h := u.p.compressed_speed u.estimates hε hq hr hγ u.contraction
    u.b u.e u.bad u.normal u.support u.base u.N u.band u.bandTrace u.finiteIndex
    u.integrableIndex u.P u.R u.factor u.restriction hk u.U u.sub u.regularization
    u.loss u.J hl u.defect u.potential
  rw [finrank_pi,Fintype.card_fin] at h
  exact h

end SectionData
end DrumProof.Grid
