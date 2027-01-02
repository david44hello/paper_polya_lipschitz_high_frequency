-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.SectionForm
public import DrumProof.PenaltyForm
public import DrumProof.SectionIndex
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open MeasureTheory Set Real Filter Phase
open scoped ENNReal FourierTransform

set_option autoImplicit false

variable {m : ℕ} {S Z : Set (E m)} {hS : MeasurableSet S} {γ b : ℝ} {u : E m → ℝ}

def wallPenalty (b : ℝ) (ν : Measure (E m)) (u : E m → ℝ) :=
  b * ∫ y, portion (middle m) u y ^ 2 ∂ν

def wallForm (γ b : ℝ) (ν : Measure (E m)) (v : sectionSpace hS) :=
  multiplier square v.val - (1-γ)*multiplier high v.val - wallPenalty b ν v.val

def wallControl (b : ℝ) (ν : Measure (E m)) (v : sectionSpace hS) :=
  √(multiplier weight v.val + wallPenalty b ν v.val)

theorem wall_penalty_nonneg (hb : 0 ≤ b) (ν : Measure (E m)) (u : E m → ℝ) :
    0 ≤ wallPenalty b ν u := mul_nonneg hb (integral_nonneg fun _ => sq_nonneg _)

theorem wall_control_sq (hb : 0 ≤ b) (ν : Measure (E m)) (v : sectionSpace hS) :
    wallControl b ν v ^ 2 = multiplier weight v.val + wallPenalty b ν v.val :=
  sq_sqrt (add_nonneg (integral_nonneg fun _ => mul_nonneg (weight_nonneg _) (sq_nonneg _))
    (wall_penalty_nonneg hb _ _))

theorem wall_eq (γ b : ℝ) (ν : Measure (E m)) {v : sectionSpace hS}
    (hu : u ∈ testFunctions S) (he : u =ᵐ[volume] v.val) :
    wallForm γ b ν v = mass u - energy u + γ*multiplier high u - wallPenalty b ν u := by
  unfold wallForm wallPenalty
  rw [← multiplier_congr he,← multiplier_congr he,← portion_congr he,← form_eq hu]
  ring

theorem wall_profile {v : sectionSpace hS} (hv : v ∈ core hS)
    (hg : γ ≤ 1/2) (hb : 0 ≤ b) (ν : Measure (E m)) :
    wallForm γ b ν v ≤ multiplier f v.val ∧
    (0 < wallForm γ b ν v → wallControl b ν v ^ 2 ≤ 3 * multiplier f v.val) ∧
    ∀ s : ℝ, 0 < s → s ≤ 1/2 →
      wallForm γ b ν v - multiplier square v.val - s * multiplier f v.val ≤
        -s*wallControl b ν v ^ 2 := by
  obtain ⟨u,hu,he⟩ := hv
  have hG := wall_control_sq hb ν v
  unfold wallPenalty at hG
  rw [← multiplier_congr he,← portion_congr he] at hG
  rw [← multiplier_congr he,← multiplier_congr he]
  exact smooth_profile hu hG (wall_eq γ b ν hu he) hg (wall_penalty_nonneg hb ν u)

/-- The inverse transform of the restricted amplitude is continuous and uniformly
bounded, so even a singular finite measure can be used for the square integral. -/
theorem wall_portion_mem {v : sectionSpace hS} (hv : v ∈ core hS)
    {A : Set (E m)} (ha : MeasurableSet A) (ν : Measure (E m)) [IsFiniteMeasure ν] :
    MemLp (portion A v.val) 2 ν := by
  let g := A.indicator (amplitude v.val)
  change MemLp (inverse g) 2 ν
  have hc : Continuous (inverse g) := inverse_continuous ((core_integrable hv).indicator ha)
  refine MemLp.of_bound hc.aestronglyMeasurable (‖(normal m : ℂ)‖ * ∫ ξ, ‖g ξ‖) ?_
  refine Eventually.of_forall fun y => ?_
  rw [Real.norm_eq_abs,inverse_formula]
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (Real.norm_fourier_le_integral_norm _ _) (norm_nonneg _)

theorem wall_quad (hS : MeasurableSet S) (hf : volume S ≠ ⊤)
    (γ b : ℝ) (ν : Measure (E m)) [IsFiniteMeasure ν] :
    QuadraticOn (fun v : core hS => wallForm γ b ν v.val) := by
  have hp := integral_quad (ν := ν) (portionMap hS hf (middle_meas m))
    (fun v : core hS => wall_portion_mem v.property (middle_meas m) ν)
  simp_rw [portion_apply] at hp
  simpa [sectionForm,penaltyMass,wallForm,wallPenalty] using
    (form_quad hS hf γ ∅).sub (hp.mul b)

theorem wall_le_section {v : sectionSpace hS} (hv : v ∈ core hS)
    (hg : γ ≤ 1/4) (hb : 1/4 ≤ b) {ν : Measure (E m)} [IsFiniteMeasure ν]
    (hν : volume.restrict Z ≤ ν) :
    wallForm γ b ν v ≤ sectionForm (1/4) Z v := by
  have hh : 0 ≤ multiplier high v.val := integral_nonneg fun _ =>
    mul_nonneg (le_max_right _ _) (sq_nonneg _)
  have hi := (wall_portion_mem hv (middle_meas m) ν).integrable_sq
  have hm := integral_mono_measure hν (Eventually.of_forall fun _ => sq_nonneg _) hi
  unfold wallForm sectionForm wallPenalty penaltyMass
  exact sub_le_sub (sub_le_sub le_rfl (mul_le_mul_of_nonneg_right (sub_le_sub le_rfl hg) hh))
    (mul_le_mul hb hm (integral_nonneg fun _ => sq_nonneg _) (by linarith only [hb]))

end DrumProof.Grid.Frequency
