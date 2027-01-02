-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.SectionEnlargement
public import DrumProof.CoarseSpeed
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Barrier
open Module Phase ProjectionLoss Filter
open scoped InnerProductSpace Topology

set_option autoImplicit false

variable {S W : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- A finite enlargement of the nodal span with the two pencils used by
`Localization.speed` in the same repaired metric. -/
structure Lift (B C : S →ₗ[ℝ] S) (domain : Submodule ℝ S) (L : S → ℝ)
    (M : ℝ) (R : S →ₗ[ℝ] W) (nodes : Submodule ℝ S) (ρ : ℝ) where
  U : Submodule ℝ S
  [finite : FiniteDimensional ℝ U]
  contains : nodes ≤ U
  sub : U ≤ domain
  pos : 0 < ρ
  loss : ∀ x ∈ U, ‖B x - U.starProjection (B x)‖ ≤ ρ * ‖x‖
  J : U →ₗ[ℝ] U
  inverse : ∀ x, J x - compression U C (J x) = x
  defect : Pencil (fun x : U =>
      ⟪J (repaired U B ρ x),repaired U B ρ x⟫_ℝ - L x - M*‖R x‖^2)
      (fun x : U => ⟪repaired U B ρ x,x⟫_ℝ) (Fin (finrank ℝ U))
  potential : Pencil (fun x : U => -(M*‖R x‖^2))
      (fun x : U => ⟪repaired U B ρ x,x⟫_ℝ) (Fin (finrank ℝ U))

attribute [instance] Lift.finite

/-- Every sufficiently small positive shift works, so finitely many coarse
sections can use a common shift while retaining their entire nodal spans. -/
theorem Lift.enlarge {B C : S →ₗ[ℝ] S} {domain nodes : Submodule ℝ S} {L : S → ℝ}
    {ι : Type} (b : HilbertBasis ι ℝ S)
    (he : ∀ i, ∃ m : ℝ, 0 ≤ m ∧ B (b i) = m • b i)
    (hsum : Summable (fun i => ⟪B (b i),b i⟫_ℝ))
    (hB : B.IsSymmetric) (hb : ∀ x, 0 ≤ ⟪B x,x⟫_ℝ)
    (hC : C.IsSymmetric) (hkin : ∀ x, 0 ≤ ⟪C x,x⟫_ℝ ∧ ⟪C x,x⟫_ℝ ≤ 1/2 * ‖x‖^2)
    (hd : Dense (domain : Set S)) (hL : QuadraticOn (fun x : domain => L x))
    (M : ℝ) (R : S →ₗ[ℝ] W) [FiniteDimensional ℝ nodes] (hw : nodes ≤ domain)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∃ a : Lift B C domain L M R nodes ρ, ρ * finrank ℝ a.U < η := by
  choose m hn hm using he
  have hs : Summable m := by
    simpa only [hm,real_inner_smul_left,real_inner_self_eq_norm_sq,b.orthonormal.1,
      one_pow,mul_one] using hsum
  filter_upwards [self_mem_nhdsWithin,
    enlargement b hB hn hm hs domain hd nodes hw hη] with ρ hρ hU
  obtain ⟨U,hf,hu,hsub,hsmall,hloss⟩ := hU
  obtain ⟨J,hjs,hj⟩ := inverse_exists C hC (fun x => (hkin x).2) U
  let A := repaired U B ρ
  have hpos : ∀ x : U, x ≠ 0 → 0 < ⟪A x,x⟫_ℝ := repaired_positive hb hρ
  have hA : QuadraticOn (fun x : U => ⟪A x,x⟫_ℝ) :=
    QuadraticOn.operator _ (repaired_symm U hB ρ)
  have hLU : QuadraticOn (fun x : U => L x) := hL.pull (Submodule.inclusion hsub)
  have hR : QuadraticOn (fun x : U => M*‖R x‖^2) :=
    (QuadraticOn.sq_norm (R.comp U.subtype)).mul M
  have hD := (((QuadraticOn.operator J hjs).pull A).sub hLU).sub hR
  obtain ⟨f⟩ := hD.pencil hA hpos
  obtain ⟨g⟩ := hR.neg.pencil hA hpos
  exact ⟨⟨U,hu,hsub,hρ,fun x _ => hloss x,J,hj,f,g⟩,hsmall⟩

end DrumProof.Barrier
