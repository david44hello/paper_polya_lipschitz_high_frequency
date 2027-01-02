-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.BallConditions
public import DrumProof.SectionEnergies
public import DrumProof.GridCore
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real
open scoped InnerProductSpace FourierTransform

set_option autoImplicit false

/-- The compressed band projection has physical multiplier supported on
the squared frequencies in (1, J²]. -/
theorem band_physical {m : ℕ} (J : ℝ) {S : Set (E m)} (hS : MeasurableSet S)
    {v : sectionSpace hS} (hv : Integrable v.val) :
    ⟪bandOp J hS v,v⟫_ℝ = multiplier (bandWeight J) v.val := by
  rw [band_value,← norm_integral]
  let F := fun ξ : E m => bandWeight J (kin ξ) * ‖𝓕 (toC v.val) ξ‖^2
  have he : (fun ξ => bandWeight J (‖ξ‖^2) * ‖amplitude v.val ξ‖^2) =
      fun ξ => ((2*π)^m)⁻¹ * F ((2*π)⁻¹ • ξ) := by
    funext ξ
    unfold F
    rw [amplitude_norm,kin,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
      ← mul_assoc (2*π),mul_inv_cancel₀ (by positivity),one_mul,mul_left_comm]
  unfold multiplier
  rw [he,integral_const_mul,Measure.integral_comp_inv_smul_of_nonneg volume F (by positivity),
    smul_eq_mul,← mul_assoc,finrank_euclideanSpace_fin,inv_mul_cancel₀ (by positivity),one_mul]
  apply integral_congr_ae
  filter_upwards [upper_ae J ((sectionMetric hS).J v),embedding_ae _ hv] with ξ h h'
  have hs : ξ ∈ shell m J ↔ kin ξ ∈ Ioc 1 (J^2) := Iff.rfl
  unfold F bandWeight
  rw [h]
  by_cases hx : ξ ∈ shell m J
  · rw [indicator_of_mem hx,indicator_of_mem (hs.mp hx),one_mul]
    exact congrArg (fun z => ‖z‖^2) h'
  rw [indicator_of_notMem hx,indicator_of_notMem (mt hs.mpr hx),norm_zero,
    zero_pow (by decide : 2 ≠ 0),zero_mul]

end DrumProof.Grid.Frequency
