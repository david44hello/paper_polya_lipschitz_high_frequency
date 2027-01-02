-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.OccupiedLoss
public import DrumProof.PlaneMass
public import DrumProof.PlaneLoss
public import DrumProof.SpectralRows
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

open Barrier Phase Module

variable {m N : ℕ} {D K : Set (E m)} {hD : MeasurableSet D} {hK : MeasurableSet K}
    {σ : Measure (E m)} {u c p t : ℝ}

theorem occupation_gap {B : Set (E m)} (hD : MeasurableSet D) (hB : MeasurableSet B)
    (hf : volume D ≠ ⊤) (hBD : B ⊆ D)
    (e : Fin N → sectionSpace hD) (he : Orthonormal ℝ e)
    (lam r : Fin N → ℝ) (hlam : ∀ i, lam i ≤ 1) (hr : ∀ i, 0 ≤ r i)
    (hi : ∀ i, Integrable (fun ξ => kin ξ * ‖𝓕 (toC (e i).val) ξ‖^2))
    (henergy : ∀ i, (∫ ξ, kin ξ * ‖𝓕 (toC (e i).val) ξ‖^2) + r i ≤ lam i) :
    vol (unitCore m) * vol B ≤
      (8/3)*(firstBulk m * vol D - first lam - ∑ i, r i) +
        2 * ∑ i, ‖sectionRestrict hD hB (e i)‖^2 := by
  let U := Submodule.span ℝ (Set.range e)
  let _ : FiniteDimensional ℝ U := FiniteDimensional.span_of_finite ℝ (Set.finite_range e)
  let Q := sectionRestrict hD hB
  let P := U.starProjection.toLinearMap
  let f := fun ξ => ‖Q (P (component hD hf ξ Complex.reCLM))‖^2 +
    ‖Q (P (component hD hf ξ Complex.imCLM))‖^2
  let d := fun ξ => vol D - ∑ i, ‖𝓕 (toC (e i).val) ξ‖^2
  obtain ⟨hd,h₁⟩ := occupied_loss hD hf e he lam r hlam hr hi henergy
    (plane_loss_nonneg hD hf e he)
  obtain ⟨hf',h₂⟩ := plane_mass hD hB hBD hf e he
  have hB' : IntegrableOn (fun _ => vol B) (unitCore m) := integrableOn_const measure_ball_lt_top.ne
  have hm : IntegrableOn (fun ξ => 2*d ξ + 2*f ξ) (unitCore m) :=
    (hd.const_mul _).add ((show Integrable f from hf').integrableOn.const_mul _)
  have h := integral_mono hB' hm (plane_loss hD hB hf e he hBD)
  rw [setIntegral_const,smul_eq_mul,
    integral_add (hd.const_mul 2) ((show Integrable f from hf').integrableOn.const_mul 2),
    integral_const_mul,integral_const_mul] at h
  have hu : (∫ ξ in unitCore m, f ξ) ≤ ∑ i, ‖sectionRestrict hD hB (e i)‖^2 :=
    (setIntegral_le_integral (show Integrable f from hf') (Eventually.of_forall
      fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))).trans_eq h₂
  change 3/4 * (∫ ξ in unitCore m, d ξ) + _ ≤ _ at h₁
  change vol (unitCore m) * vol B ≤ 2 * (∫ ξ in unitCore m, d ξ) + 2 * (∫ ξ in unitCore m, f ξ) at h
  linarith only [h,h₁,hu]

/-- A strip whose modal mass is controlled by the wall cost and a
local energy bound forces a first-order Riesz deficit at the old ends. -/
theorem first_deficit {X l C : ℝ} (hD : MeasurableSet D) (hf : volume D ≠ ⊤)
    {B : Set (E m)} (hB : MeasurableSet B) (hBD : B ⊆ D)
    (e : Fin N → sectionSpace hD) (he : Orthonormal ℝ e)
    (lam r : Fin N → ℝ) (hlam : ∀ i, lam i ≤ 1) (hr : ∀ i, 0 ≤ r i)
    (hi : ∀ i, Integrable (fun ξ => kin ξ * ‖𝓕 (toC (e i).val) ξ‖^2))
    (henergy : ∀ i, (∫ ξ, kin ξ * ‖𝓕 (toC (e i).val) ξ‖^2) + r i ≤ lam i)
    (hX : 0 ≤ X) (hl : 0 < l) (hl' : l ≤ 1/4) (hvol : vol B = l*X)
    (hc : C*l ≤ vol (unitCore m)/4)
    (hs : (∑ i, ‖sectionRestrict hD hB (e i)‖^2) ≤ 2*l*(∑ i, r i) + C*l^2*X) :
    first lam ≤ firstBulk m * vol D - vol (unitCore m)*l/8*X := by
  have h := occupation_gap hD hB hf hBD e he lam r hlam hr hi henergy
  rw [hvol] at h
  have hp := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hr i)
  linarith only [h,hs,mul_le_mul_of_nonneg_right hc (mul_nonneg hl.le hX),
    mul_le_mul_of_nonneg_right hl' hp,hp,mul_nonneg (vol_unitCore_pos m).le (mul_nonneg hl.le hX)]

end DrumProof.Grid.Frequency
