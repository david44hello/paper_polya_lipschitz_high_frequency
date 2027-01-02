-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.IndexProjection
public import DrumProof.Projection
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Barrier
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

open Module Phase Projection Grid

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A B R D : H →ₗ[ℝ] H} {δ α t : ℝ} {domain : Submodule ℝ H} {L : H → ℝ} {n : ℕ}

/-- A positive-index estimate on the form domain gives a finite
projection controlling the entire discrepancy. -/
theorem defect_projection (hs : D.IsSymmetric)
    (hq : QuadraticOn (fun v : domain => L v.val))
    (hi : IndexLE domain L D α n) (hd : 0 < δ)
    (he : ∀ v ∈ domain, v ≠ 0 → L v < ‖D v‖^2 + α*⟪D v,v⟫_ℝ + δ*‖v‖^2) :
    ∃ (U : Submodule ℝ H) (_ : FiniteDimensional ℝ U), finrank ℝ U ≤ n ∧
    ∀ v ∈ domain, L v ≤ ‖D v‖^2 + α*⟪D v,v⟫_ℝ + δ*‖U.starProjection v‖^2 := by
  let F (v : domain) := L v - ‖D v‖^2 - α * ⟪D v,v.val⟫_ℝ
  have hf : QuadraticOn F :=
    (hq.sub (QuadraticOn.sq_norm (D.comp domain.subtype))).sub
      (((QuadraticOn.operator D hs).pull domain.subtype).mul α)
  have hb (v : domain) (hv : v ≠ 0) : F v < δ * ‖domain.subtype v‖^2 := by
    have h₀ := he v.val v.property fun h => hv (Subtype.ext h)
    change L v - ‖D v‖^2 - α * ⟪D v,v.val⟫_ℝ < δ * ‖v.val‖^2
    linarith only [h₀]
  have hpos (Y : Submodule ℝ domain) (hy : FiniteDimensional ℝ Y)
      (h : ∀ v ∈ Y, v ≠ 0 → 0 < F v) : finrank ℝ Y ≤ n := by
    rw [(Y.equivMapOfInjective domain.subtype domain.subtype_injective).finrank_eq]
    refine hi (Y.map domain.subtype) inferInstance ?_ ?_
    · rintro _ ⟨v,_,rfl⟩
      exact v.property
    rintro _ ⟨v,hv,rfl⟩ hn
    have hw := h v hv (fun hz => hn (by rw [hz,map_zero]))
    change ‖D v.val‖^2 + α*⟪D v.val,v.val⟫_ℝ < L v.val
    unfold F at hw
    linarith only [hw]
  obtain ⟨U,hU,hN,hq'⟩ := index_projection domain.subtype hf hd hb hpos
  refine ⟨U,hU,hN,?_⟩
  intro v hv
  have h := hq' ⟨v,hv⟩
  change L v - ‖D v‖^2 - α * ⟪D v,v⟫_ℝ ≤ δ*‖U.starProjection v‖^2 at h
  linarith only [h]

/-- Repair the negative part without assuming a discrete spectrum. -/
theorem repair_projection (A B : H →ₗ[ℝ] H) [FiniteDimensional ℝ (LinearMap.range (A-B))]
    (ha : ∀ x, 0 ≤ ⟪A x,x⟫_ℝ) (hb : B.IsSymmetric)
    (hd : 0 < δ) (hl : ∀ x, -δ*‖x‖^2 ≤ ⟪B x,x⟫_ℝ) :
    ∃ (U : Submodule ℝ H) (_ : FiniteDimensional ℝ U),
      finrank ℝ U ≤ finrank ℝ (LinearMap.range (A-B)) ∧
      ∀ x, 0 ≤ ⟪(B + (2*δ) • U.starProjection.toLinearMap) x,x⟫_ℝ := by
  have hi (Y : Submodule ℝ H) (_ : FiniteDimensional ℝ Y)
      (h : ∀ x ∈ Y, x ≠ 0 → 0 < -⟪B x,x⟫_ℝ) :
      finrank ℝ Y ≤ finrank ℝ (LinearMap.range (A-B)) := by
    let M := (A-B).rangeRestrict.comp Y.subtype
    apply LinearMap.finrank_le_finrank_of_injective (f := M)
    apply (injective_iff_map_eq_zero M).mpr
    intro x hx
    by_contra hn
    have he : A x.val - B x.val = 0 := congrArg Subtype.val hx
    have ht := ha x.val
    rw [sub_eq_zero.mp he] at ht
    exact (not_lt.mpr ht) (neg_pos.mp (h x.val x.property fun hh => hn (Subtype.ext hh)))
  have hu (x : H) (hx : x ≠ 0) : -⟪B x,x⟫_ℝ < (2*δ) * ‖LinearMap.id (R := ℝ) x‖^2 := by
    rw [LinearMap.id_apply]
    linarith only [hl x,mul_pos hd (sq_pos_of_pos (norm_pos_iff.mpr hx))]
  obtain ⟨U,hf,hr,hp⟩ := index_projection LinearMap.id (QuadraticOn.operator B hb).neg
    (show 0 < 2*δ by positivity) hu hi
  refine ⟨U,hf,hr,?_⟩
  intro x
  have h : -⟪B x,x⟫_ℝ ≤ (2*δ) * ‖U.starProjection x‖^2 := hp x
  rw [LinearMap.add_apply,LinearMap.smul_apply,inner_add_left,real_inner_smul_left,wall_projection_value]
  linarith only [h]

end DrumProof.Barrier
