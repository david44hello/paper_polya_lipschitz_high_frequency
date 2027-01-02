-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.BarrierStrip
public import DrumProof.Restriction
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Barrier
open MeasureTheory Real Grid.LowBand
open scoped InnerProductSpace

variable {R ζ b γ A B G N T L : ℝ}

/-- A and B are the squared L² norms of the high-frequency part and its
axial derivative. U includes the volume term and the trace on the openings. -/
theorem tail_scale (hr : 2 ≤ R) (hζ : 0 < ζ) (hc : 256 ≤ R * ζ^2)
    (hG : 0 ≤ G) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hw : R^2*A ≤ 4*G^2) (hd : B ≤ 4*G^2) {U : ℝ}
    (hu : U^2 ≤ 2*A + 2*(√A * √B)) : U ≤ ζ/4*G := by
  have hp : 0 < R := by linarith
  have ha' : R*√A ≤ 2*G := by
    have h : (R*√A)^2 ≤ (2*G)^2 := by
      rw [mul_pow,sq_sqrt ha]
      linarith
    nlinarith only [h,show 0 ≤ 2*G by positivity]
  have hb' : √B ≤ 2*G := by nlinarith only [sq_sqrt hb,hd,hG]
  have h₁ : R*(√A*√B) ≤ 4*G^2 := by
    linarith only [mul_le_mul ha' hb' (sqrt_nonneg _) (by positivity)]
  have h₂ : R*A ≤ 4*G^2 := by
    linarith only [hw,mul_le_mul_of_nonneg_right (show R ≤ R^2 by nlinarith) ha]
  have h₃ : U^2 ≤ (ζ/4*G)^2 := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [mul_le_mul_of_nonneg_left hu hp.le,h₁,h₂,
      mul_le_mul_of_nonneg_right hc (sq_nonneg G)]
  nlinarith only [h₃,show 0 ≤ ζ/4*G by positivity]

/-- High frequencies restricted to the extra volume and the openings.
The list of openings is a subset of the original ends on each line. -/
theorem opening_tail {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    (a : Z → Finset ℝ) (f : Z → ℝ → ℝ)
    (hsep : ∀ᵐ z ∂μ, ∀ i ∈ a z, ∀ j ∈ a z, i ≠ j → 1 ≤ |i - j|)
    (hu : ∀ᵐ z ∂μ, ∀ x ∈ a z, AbsolutelyContinuousOnInterval (f z) x (x+1))
    (hf : ∀ᵐ z ∂μ, MemLp (f z) 2) (hg : ∀ᵐ z ∂μ, MemLp (dx f z) 2)
    (h₀ : Integrable (lineSq f) μ) (h₁ : Integrable (lineSq (dx f)) μ)
    (hm : AEStronglyMeasurable (edgeMass a f) μ)
    (hr : 2 ≤ R) (hζ : 0 < ζ) (hc : 256 ≤ R * ζ^2) (hG : 0 ≤ G)
    (hw : R^2 * (∫ z, lineSq f z ∂μ) ≤ 4*G^2)
    (hd : (∫ z, lineSq (dx f) z ∂μ) ≤ 4*G^2)
    {U : ℝ} (hout : U^2 ≤ (∫ z, lineSq f z ∂μ) + ∫ z, edgeMass a f z ∂μ) :
    U ≤ ζ/4*G := by
  have hh := (surface_bound a f hsep hu hf hg h₀ h₁ hm).2
  exact tail_scale hr hζ hc hG
    (integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _)
    (integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _) hw hd
    (by unfold lineSq at hout hh; linarith only [hout,hh])

/-- The finite-band output combines the two pieces r < 1 and 2 ≤ r ≤ R².
A single singular value cutoff suffices for this combined restriction. -/
theorem opening_conditions {S F W : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {domain : Submodule ℝ S} (P : S →ₗ[ℝ] F) (bounded near tail out : S →ₗ[ℝ] W)
    (size : S → ℝ) {C : ℝ} (hζ : 0 < ζ) (hb : 16 ≤ b * ζ^2)
    (ht : TraceBound domain P bounded C)
    (he : ∀ v ∈ domain, ‖P v‖^2 + b*‖near v‖^2 ≤ size v ^ 2)
    (hn : ∀ v ∈ domain, 0 ≤ size v)
    (hh : ∀ v ∈ domain, ‖tail v‖ ≤ ζ/4*size v)
    (hs : ∀ v ∈ domain, out v = bounded v + near v + tail v) :
    ∃ m : ℕ, m * ζ^2 ≤ 4*C ∧ ∃ D : S →ₗ[ℝ] (Fin m → ℝ),
      ∀ v ∈ domain, D v = 0 → ‖out v‖ ≤ ζ*size v := by
  have hp : 0 < b := pos_of_mul_pos_left (by linarith : 0 < b * ζ^2) (sq_nonneg _)
  obtain ⟨m,hm,D,hD⟩ := ht.conditions (show 0 < ζ/2 by positivity)
  refine ⟨m,by linarith only [hm],D,?_⟩
  intro v hv h
  have hn' := hn v hv
  have ha := he v hv
  have h₁ : ‖P v‖ ≤ size v := by
    nlinarith only [ha,hn',mul_nonneg hp.le (sq_nonneg ‖near v‖)]
  have h₂ : ‖near v‖ ≤ ζ/4 * size v := by
    have hsq : ‖near v‖^2 ≤ (ζ/4*size v)^2 := by
      linarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg ‖near v‖),
        mul_le_mul_of_nonneg_left ha (sq_nonneg ζ),sq_nonneg (ζ*‖P v‖)]
    nlinarith only [hsq,show 0 ≤ ζ/4*size v by positivity]
  rw [hs v hv]
  linarith only [norm_add_le (bounded v+near v) (tail v),norm_add_le (bounded v) (near v),
    hh v hv,hD v hv h,mul_le_mul_of_nonneg_left h₁ hζ.le,h₂]

end DrumProof.Barrier
