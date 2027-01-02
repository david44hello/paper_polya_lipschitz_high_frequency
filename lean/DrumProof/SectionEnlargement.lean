-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.QuadraticCoordinates
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.SectionBase
open Module Phase ProjectionLoss Filter
open scoped InnerProductSpace Topology

variable {ε q r : ℝ} (u : SectionBase ε q r)

/-- Data used before enlarging the finite span of nodal slices. -/
structure Regular : Prop where
  dense : Dense (u.domain : Set u.Y.carrier)
  form : QuadraticOn (fun x : u.domain => u.L x)
  nonneg : ∀ v, 0 ≤ ⟪u.N v,v⟫_ℝ
  symmetric : u.N.IsSymmetric
  diagonal : ∀ i, ∃ m : ℝ, 0 ≤ m ∧ u.p.metric ε (u.b i) = m • u.b i

structure Enlargement (nodes : Submodule ℝ u.Y.carrier) (k γ ρ : ℝ) where
  U : Submodule ℝ u.Y.carrier
  [finite : FiniteDimensional ℝ U]
  contains : nodes ≤ U
  sub : U ≤ u.domain
  pos : 0 < ρ
  loss : ∀ x ∈ U, ‖u.p.metric ε x - U.starProjection (u.p.metric ε x)‖ ≤ ρ * ‖x‖
  J : U →ₗ[ℝ] U
  inverse : ∀ x, J x - compression U (u.p.kinetic ε γ u.N) (J x) = x
  defect : Pencil (fun x : U =>
      ⟪J (repaired U (u.p.metric ε) ρ x),repaired U (u.p.metric ε) ρ x⟫_ℝ -
        u.p.adjusted ε u.L x - k*‖u.R x‖^2)
      (fun x : U => ⟪repaired U (u.p.metric ε) ρ x,x⟫_ℝ) (Fin (finrank ℝ U))
  potential : Pencil (fun x : U => -(k*‖u.R x‖^2))
      (fun x : U => ⟪repaired U (u.p.metric ε) ρ x,x⟫_ℝ) (Fin (finrank ℝ U))

attribute [instance] Enlargement.finite

variable {u} {nodes : Submodule ℝ u.Y.carrier} {k γ ρ δ : ℝ}

def Enlargement.data (a : u.Enlargement nodes k γ ρ) :
    SectionData ε q r k (finrank ℝ a.U) :=
  { toSectionBase := u
    U := a.U
    sub := a.sub
    ρ := ρ
    regularization := a.pos.le
    loss := a.loss
    J := a.J
    defect := a.defect
    potential := a.potential }

theorem Enlargement.coordinates (a : u.Enlargement nodes k γ ρ) (h : u.Regular) :
    a.data.Coordinates γ := ⟨h.nonneg,h.symmetric,h.diagonal,a.inverse⟩

/-- For every sufficiently small common shift we can retain the entire nodal span.
The correction and the kinetic inverse are constructed inside the finite enlargement. -/
theorem enlarge (h : u.Regular) (hε : ε ≤ 1/8) (hg : 0 < γ) (hg' : γ ≤ 1/8)
    [FiniteDimensional ℝ nodes] (hw : nodes ≤ u.domain) (k : ℝ) (hd : 0 < δ) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∃ a : u.Enlargement nodes k γ ρ, ρ * finrank ℝ a.U < δ := by
  choose m hn hm using h.diagonal
  have hs : Summable m := by
    have ht := (u.p.trace_change ε u.b u.e u.base).summable
    simpa only [hm,real_inner_smul_left,real_inner_self_eq_norm_sq,u.b.orthonormal.1,
      one_pow,mul_one] using ht
  filter_upwards [self_mem_nhdsWithin,
    enlargement u.b (u.p.metric_symm ε) hn hm hs u.domain h.dense nodes hw hd] with ρ hρ hU
  obtain ⟨U,hf,hu,hsub,hsmall,hloss⟩ := hU
  have hkin := u.p.kinetic_bounds u.estimates.eps hε hg hg' h.nonneg u.band
  obtain ⟨J,hjs,hj⟩ := inverse_exists _ (u.p.kinetic_symm ε γ h.symmetric) (fun x => (hkin x).2) U
  let M := repaired U (u.p.metric ε) ρ
  have hpos : ∀ x : U, x ≠ 0 → 0 < ⟪M x,x⟫_ℝ :=
    repaired_positive (u.p.metric_nonneg ε) hρ
  have hM : QuadraticOn (fun x : U => ⟪M x,x⟫_ℝ) :=
    QuadraticOn.operator _ (repaired_symm U (u.p.metric_symm ε) ρ)
  have hL : QuadraticOn (fun x : U => u.L x) :=
    h.form.pull (Submodule.inclusion hsub)
  have hA : QuadraticOn (fun x : U => u.p.adjusted ε u.L x) :=
    hL.sub ((QuadraticOn.sq_norm (u.p.coeff.comp U.subtype)).mul (penalty ε))
  have hR : QuadraticOn (fun x : U => k*‖u.R x‖^2) :=
    (QuadraticOn.sq_norm (u.R.comp U.subtype)).mul k
  have hD := (((QuadraticOn.operator J hjs).pull M).sub hA).sub hR
  obtain ⟨f⟩ := hD.pencil hM hpos
  obtain ⟨g⟩ := hR.neg.pencil hM hpos
  exact ⟨⟨U,hu,hsub,hρ,fun x _ => hloss x,J,hj,f,g⟩,hsmall⟩

end DrumProof.Grid.SectionBase
