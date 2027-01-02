-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.ChannelChain
public import DrumProof.Junction
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Phase.Channel
open Module Real
open scoped InnerProductSpace

set_option autoImplicit false

variable {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [AddCommGroup V] [Module ℝ V]

def cutValue (L : H →ₗ[ℝ] H) (ρ : ℝ) (v : V →ₗ[ℝ] H) (z : V) :=
  ⟪L (v z),v z⟫_ℝ + ρ * ⟪v z,v z⟫_ℝ

/-- Changing the metric on a fixed trace space preserves the boundary form
and the accumulated linear conditions. -/
theorem PhaseBound.changeMetric {X : Type} [AddCommGroup X] [Module ℝ X]
    [FiniteDimensional ℝ X] {A : MetricForm X} {x : V →ₗ[ℝ] X} {S : V → ℝ} {c : ℝ}
    (h : PhaseBound A x S c) (B : MetricForm X) :
    PhaseBound B x S (c + π/2 * finrank ℝ (LinearMap.range (B.form - A.form))) := by
  intro δ hd
  obtain ⟨n,D,K,hk,hn,hD⟩ := h δ hd
  have hc : B.phase hk ≤ A.phase hk + π/2 * finrank ℝ (LinearMap.range (B.form - A.form)) :=
    A.junction B hk hk LinearMap.id (fun _ => rfl)
  exact ⟨n,D,K,hk,by linarith only [hn,hc],hD⟩

private def cutMetric (U : Submodule ℝ H) (L : H →ₗ[ℝ] H) (hL : L.IsSymmetric)
    (hL' : ∀ z, 0 ≤ ⟪L z,z⟫_ℝ) {ρ : ℝ} (hρ : 0 < ρ) : MetricForm U where
  form := LinearMap.BilinForm.comp ((innerₗ H).comp L + ρ • innerₗ H) U.subtype U.subtype
  symm := by
    constructor
    intro x y
    change ⟪L x.val,y.val⟫_ℝ + ρ * ⟪x.val,y.val⟫_ℝ =
      ⟪L y.val,x.val⟫_ℝ + ρ * ⟪y.val,x.val⟫_ℝ
    rw [hL x.val y.val,real_inner_comm x.val (L y.val),real_inner_comm x.val y.val]
  pos := by
    intro x hx
    have hx' : x.val ≠ 0 := fun he => hx (Subtype.ext he)
    change 0 < ⟪L x.val,x.val⟫_ℝ + ρ * ⟪x.val,x.val⟫_ℝ
    rw [real_inner_self_eq_norm_sq]
    exact add_pos_of_nonneg_of_pos (hL' _) (mul_pos hρ (sq_pos_of_pos (norm_pos_iff.mpr hx')))

/-- At a jump the common regularization cancels. The two deviations from
the reference operator control the rank on the actual trace range. -/
theorem jump [FiniteDimensional ℝ V] (L R T : H →ₗ[ℝ] H)
    [FiniteDimensional ℝ (LinearMap.range (L-T))]
    [FiniteDimensional ℝ (LinearMap.range (R-T))]
    (hL : L.IsSymmetric) (hR : R.IsSymmetric)
    (hL' : ∀ z, 0 ≤ ⟪L z,z⟫_ℝ) (hR' : ∀ z, 0 ≤ ⟪R z,z⟫_ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) (v : V →ₗ[ℝ] H) :
    Passage (cutValue L ρ v) (cutValue R ρ v) 0
      (π/2 * ((finrank ℝ (LinearMap.range (L-T)) : ℝ) + finrank ℝ (LinearMap.range (R-T)))) := by
  let U := LinearMap.range v
  let A := cutMetric U L hL hL' hρ
  let B := cutMetric U R hR hR' hρ
  let D := B.form - A.form
  let P := ((L-T).rangeRestrict.comp U.subtype).prod ((R-T).rangeRestrict.comp U.subtype)
  have hk : LinearMap.ker P ≤ LinearMap.ker D := by
    intro x hx
    have hz := LinearMap.mem_ker.mp hx
    have h₁ : (L-T) x.val = 0 :=
      congrArg (fun y : LinearMap.range (L-T) => y.val) (congrArg Prod.fst hz)
    have h₂ : (R-T) x.val = 0 :=
      congrArg (fun y : LinearMap.range (R-T) => y.val) (congrArg Prod.snd hz)
    rw [LinearMap.sub_apply,sub_eq_zero] at h₁ h₂
    apply LinearMap.mem_ker.mpr
    ext y
    change (⟪R x.val,y.val⟫_ℝ + ρ * ⟪x.val,y.val⟫_ℝ) -
      (⟪L x.val,y.val⟫_ℝ + ρ * ⟪x.val,y.val⟫_ℝ) = 0
    rw [h₁,h₂,sub_self]
  have hdim : finrank ℝ (LinearMap.range D) ≤
      finrank ℝ (LinearMap.range (L-T)) + finrank ℝ (LinearMap.range (R-T)) := by
    let F := (LinearMap.ker P).liftQ D hk
    have hF : LinearMap.range F = LinearMap.range D := Submodule.range_liftQ _ _ _
    rw [← hF]
    refine F.finrank_range_le.trans ?_
    rw [P.quotKerEquivRange.finrank_eq]
    exact (Submodule.finrank_le _).trans_eq finrank_prod
  intro S c hs
  rw [add_zero]
  have ha := hs U A v.rangeRestrict (fun _ => rfl)
  refine PhaseBound.atTrace ((ha.changeMetric B).mono (fun _ => le_rfl) ?_) (fun _ => rfl)
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact_mod_cast hdim

end DrumProof.Phase.Channel
