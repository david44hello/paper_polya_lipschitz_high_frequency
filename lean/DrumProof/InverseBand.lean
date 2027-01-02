-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.PhysicalBand
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open MeasureTheory Set Real Filter
open scoped ENNReal FourierTransform RealInnerProductSpace

variable {m : ℕ} {S : Set (E m)} {u : E m → ℝ} {g : E m → ℂ}

def inverse (g : E m → ℂ) :=
  evaluate volume (normal m) (fun (y ξ : E m) => ⟪ξ,y⟫) g

theorem inverse_formula (g : E m → ℂ) (y : E m) :
    inverse g y = ((normal m : ℂ) * 𝓕 g ((-(2*π)⁻¹) • y)).re := by
  rw [inverse,evaluate,Real.fourier_eq',← integral_const_mul]
  apply congrArg Complex.re
  congr 1
  funext ξ
  rw [real_inner_smul_right,show -2*π*(-(2*π)⁻¹ * ⟪ξ,y⟫) = ⟪ξ,y⟫ by
    field_simp,smul_eq_mul,mul_assoc]

theorem inverse_continuous (hi : Integrable g) : Continuous (inverse g) := by
  have hc : Continuous (𝓕 g) :=
    VectorFourier.fourierIntegral_continuous (L := innerₗ (E m)) Real.continuous_fourierChar
      continuous_inner hi
  simp_rw [funext (inverse_formula g)]
  fun_prop

theorem inverse_add {h : E m → ℂ} (hi : Integrable g) (hj : Integrable h) :
    inverse (g+h) = inverse g + inverse h := by
  have he : 𝓕 (g+h) = 𝓕 g + 𝓕 h :=
    VectorFourier.fourierIntegral_add (L := innerₗ (E m)) Real.continuous_fourierChar
      continuous_inner hi hj
  funext y
  simp only [inverse_formula,he,Pi.add_apply,mul_add,Complex.add_re]

/-- Taking a real part can only decrease the squared norm. -/
theorem inverse_energy (hi : Integrable g) (hm : MemLp g 2) :
    Integrable (fun y => (inverse g y)^2) ∧
    (∫ y, (inverse g y)^2) ≤ ∫ ξ, ‖g ξ‖^2 := by
  obtain ⟨hf,he⟩ := plancherel_core hi hm
  let a := -(2*π)⁻¹
  have ha : a ≠ 0 := neg_ne_zero.mpr (by positivity)
  let B := fun y => normal m ^ 2 * ‖𝓕 g (a • y)‖^2
  have hb : Integrable B := (hf.comp_smul ha).const_mul _
  have hl (y) : inverse g y ^ 2 ≤ B y := by
    rw [inverse_formula]
    have h := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm
      ((normal m : ℂ) * 𝓕 g (a • y))) 2
    rw [sq_abs,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs] at h
    exact h
  have h₀ := hb.mono_nonneg ((inverse_continuous hi).pow 2).aestronglyMeasurable
    (Eventually.of_forall fun y => sq_nonneg _) (Eventually.of_forall hl)
  refine ⟨h₀,(integral_mono h₀ hb hl).trans_eq ?_⟩
  unfold B
  rw [integral_const_mul,Measure.integral_comp_smul volume (fun ξ => ‖𝓕 g ξ‖^2) a,
    he,smul_eq_mul,normal_sq,finrank_euclideanSpace_fin,abs_inv,abs_pow,
    show |a| = (2*π)⁻¹ by unfold a; rw [abs_neg,abs_of_pos (by positivity)],
    inv_pow,inv_inv,← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]

def portion (A : Set (E m)) (u : E m → ℝ) := inverse (A.indicator (amplitude u))

theorem portion_energy (hu : u ∈ testFunctions S) {A : Set (E m)} (ha : MeasurableSet A) :
    Integrable (fun y => portion A u y ^ 2) ∧
      (∫ y, portion A u y ^ 2) ≤ ∫ ξ in A, ‖amplitude u ξ‖^2 := by
  have h := inverse_energy ((amplitude_integrable hu).indicator ha)
    ((amplitude_mass hu).1.indicator ha.nullMeasurableSet)
  have he : (fun ξ => ‖A.indicator (amplitude u) ξ‖^2) =
      A.indicator (fun ξ => ‖amplitude u ξ‖^2) := by
    funext ξ
    by_cases hx : ξ ∈ A <;> simp [hx]
  rw [he,integral_indicator ha] at h
  exact h

theorem low_portion (u : E m → ℝ) : low u = portion (Metric.ball 0 1) u := by
  funext y
  unfold low portion inverse evaluate
  rw [← integral_indicator measurableSet_ball]
  apply congrArg Complex.re
  congr 1
  funext ξ
  by_cases hx : ξ ∈ Metric.ball (0:E m) 1 <;> simp [hx]

end DrumProof.Grid.Frequency
