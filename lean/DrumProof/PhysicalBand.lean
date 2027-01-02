-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.SpectralMeasure
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open MeasureTheory Set Real Filter Metric LowBand
open scoped RealInnerProductSpace ENNReal

variable {m : ℕ} {S : Set (E m)}

theorem finite_one : finiteBand (V := E m) 1 = ball 0 1 := by
  ext x
  rw [mem_ball_zero_iff]
  constructor
  · rintro (hx|hx)
    · exact hx
    nlinarith [hx.1,hx.2,norm_nonneg x]
  exact fun hx => Or.inl hx

theorem low_identity (u : E m → ℝ) :
    finiteEnergy volume 1 (amplitude u) = multiplier f u := by
  rw [finiteEnergy,finite_one,multiplier,← integral_indicator measurableSet_ball]
  congr 1
  funext x
  by_cases hx : x ∈ ball (0:E m) 1
  · rw [indicator_of_mem hx,weight,high,max_eq_right,add_zero]
    nlinarith [mem_ball_zero_iff.mp hx,norm_nonneg x]
  rw [indicator_of_notMem hx,f,max_eq_right,sqrt_zero,zero_mul]
  nlinarith [not_lt.mp (mt mem_ball_zero_iff.mpr hx)]

theorem low_le_mass {u : E m → ℝ} (h₁ : Integrable u) (h₂ : MemLp u 2) :
    multiplier f u ≤ mass u := by
  obtain ⟨ha,he⟩ := amplitude_L2 h₁ h₂
  have hi := ha.norm.integrable_sq
  have h (ξ : E m) : f (‖ξ‖^2)*‖amplitude u ξ‖^2 ≤ ‖amplitude u ξ‖^2 := by
    refine mul_le_of_le_one_left (sq_nonneg _) ?_
    unfold f
    simp
  rw [← he]
  apply integral_mono _ hi h
  exact hi.mono_nonneg ((show Measurable (fun ξ : E m => f (‖ξ‖^2)) by
    unfold f; fun_prop).aestronglyMeasurable.mul hi.aestronglyMeasurable)
    (Eventually.of_forall fun _ => mul_nonneg (sqrt_nonneg _) (sq_nonneg _))
    (Eventually.of_forall h)

def low (u : E m → ℝ) :=
  evaluate (volume.restrict (ball 0 1)) (normal m) (fun (y ξ : E m) => ⟪ξ,y⟫) (amplitude u)

def lowCost (m : ℕ) := boundedCost (volume : Measure (E m)) (normal m) 1

abbrev RealSpace (m : ℕ) := Lp ℝ 2 (volume : Measure (E m))
abbrev LowSpace (m : ℕ) := Lp ℂ 2 ((volume : Measure (E m)).restrict (finiteBand 1))

theorem supported_integrable (hS : volume S ≠ ⊤) (u : RealSpace m)
    (hu : ∀ᵐ x, x ∉ S → u x = 0) : Integrable u := by
  have hv := integrableOn_Lp_of_measure_ne_top u (by norm_num : (1:ℝ≥0∞) ≤ 2)
    (show volume (toMeasurable volume S) ≠ ⊤ by simpa using hS)
  apply (hv.integrable_indicator (measurableSet_toMeasurable _ _)).congr
  filter_upwards [hu] with x hx
  by_cases hh : x ∈ toMeasurable volume S
  · exact indicator_of_mem hh _
  rw [indicator_of_notMem hh,hx (fun h => hh (subset_toMeasurable volume S h))]

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Construct the factor of the free quadratic form and the restriction of the
lower band to a finite measure, on all inputs supported in the section. -/
theorem potential_maps [NeZero m] (hS : volume S ≠ ⊤)
    (J : Y →ₗ[ℝ] RealSpace m) (hJ : ∀ v, ∀ᵐ x, x ∉ S → J v x = 0)
    (ν : Measure (E m)) [IsFiniteMeasure ν] :
    ∃ (P : Y →ₗ[ℝ] LowSpace m) (R : Y →ₗ[ℝ] Lp ℝ 2 ν),
      (∀ v, ‖P v‖^2 = multiplier f (J v)) ∧
      (∀ v, ⇑(R v) =ᵐ[ν] low (J v)) ∧
      TraceBound ⊤ P R (lowCost m * ν.real univ) := by
  have h₁ v := supported_integrable hS (J v) (hJ v)
  let g := transform J h₁
  have hg v : MemLp (g v) 2 := (amplitude_L2 (h₁ v) (Lp.memLp _)).1
  obtain ⟨P,R,hp,hr,h⟩ := bounded_maps ν (normal m) le_rfl
    (θ := fun (y ξ : E m) => ⟪ξ,y⟫) (fun _ => by fun_prop) (fun _ => by fun_prop) hg
  refine ⟨P,R,fun v => (hp v).trans (low_identity _),?_,h⟩
  intro v
  have hh := hr v
  rw [finiteOutput,finite_one] at hh
  exact hh

end DrumProof.Grid.Frequency
