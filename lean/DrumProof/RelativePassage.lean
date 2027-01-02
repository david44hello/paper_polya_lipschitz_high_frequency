-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.TrialSegment
public import DrumProof.ChannelDet
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Phase.Channel
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

variable {H V X : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [AddCommGroup V] [Module ℝ V] [AddCommGroup X] [Module ℝ X]
    {ρ ε r : ℝ}

private def pullMetric (j : X →ₗ[ℝ] H) (hj : Function.Injective j)
    (T : H →ₗ[ℝ] H) (hs : T.IsSymmetric) (hp : ∀ v, 0 ≤ ⟪T v,v⟫_ℝ)
    (hρ : 0 < ρ) : MetricForm X where
  form := LinearMap.BilinForm.comp ((innerₗ H).comp T + ρ • innerₗ H) j j
  symm := by
    constructor
    intro x y
    change ⟪T (j x),j y⟫_ℝ + ρ * ⟪j x,j y⟫_ℝ = ⟪T (j y),j x⟫_ℝ + ρ * ⟪j y,j x⟫_ℝ
    rw [hs,real_inner_comm (j x) (T (j y)),real_inner_comm (j x) (j y)]
  pos := by
    intro x hx
    change 0 < ⟪T (j x),j x⟫_ℝ + ρ * ⟪j x,j x⟫_ℝ
    have hn : j x ≠ 0 := fun he => hx (hj (he.trans (map_zero _).symm))
    rw [real_inner_self_eq_norm_sq]
    exact add_pos_of_nonneg_of_pos (hp _) (mul_pos hρ (sq_pos_of_pos (norm_pos_iff.mpr hn)))

private theorem replace_metric [FiniteDimensional ℝ X] {A B : MetricForm X}
    {x : V →ₗ[ℝ] X} {S : V → ℝ} {c : ℝ}
    (h : PhaseBound A x S c)
    (hp : ∀ {K : LinearMap.BilinForm ℝ X} (hk : K.IsSymm), B.phase hk ≤ A.phase hk + r) :
    PhaseBound B x S (c+r) := by
  intro δ hd
  obtain ⟨n,D,K,hk,hn,hD⟩ := h δ hd
  exact ⟨n,D,K,hk,by linarith only [hn,hp hk],hD⟩

variable [FiniteDimensional ℝ V]

/-- Test the phase difference on the actual range of the trace, before
removing the common regularization from the two metrics. -/
theorem switch_of_phase (T A : H →ₗ[ℝ] H)
    (ht : T.IsSymmetric) (ha : A.IsSymmetric)
    (ht' : ∀ v, 0 ≤ ⟪T v,v⟫_ℝ) (ha' : ∀ v, 0 ≤ ⟪A v,v⟫_ℝ)
    (v : V →ₗ[ℝ] H)
    (hp : ∀ ρ : ℝ, 0 < ρ → ∀ (P Q : MetricForm (LinearMap.range v)),
      (∀ x y, P.form x y = ⟪T x.val,y.val⟫_ℝ + ρ*⟪x.val,y.val⟫_ℝ) →
      (∀ x y, Q.form x y = ⟪A x.val,y.val⟫_ℝ + ρ*⟪x.val,y.val⟫_ℝ) →
      ∀ {K : LinearMap.BilinForm ℝ (LinearMap.range v)} (hk : K.IsSymm),
        Q.phase hk ≤ P.phase hk + r) :
    LimitPassage (traceFamily T v) (traceFamily A v) 0 r := by
  intro δ hd
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  let U := LinearMap.range v
  let P := pullMetric U.subtype Subtype.val_injective T ht ht' (show 0 < ρ from hρ)
  let Q := pullMetric U.subtype Subtype.val_injective A ha ha' (show 0 < ρ from hρ)
  intro S c hs
  rw [add_zero]
  have hh := hs U P v.rangeRestrict (fun _ => rfl)
  have hh' := replace_metric hh (B := Q) (hp ρ hρ P Q (fun _ _ => rfl) (fun _ _ => rfl))
  exact PhaseBound.atTrace (hh'.mono (fun _ => le_rfl) (by linarith only [hd])) (fun _ => rfl)

end DrumProof.Phase.Channel
