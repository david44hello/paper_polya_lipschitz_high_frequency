-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.WallCut
public import DrumProof.WallForm
public import DrumProof.SectionIndex
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

set_option autoImplicit false

variable {m : ℕ} {D : Set (E m)} {hD : MeasurableSet D} {u : E m → ℝ}

/-- Use the full inverse transform so that the penalty is well defined even
when the barrier measure is singular with respect to volume. -/
def barrierForm (σ : Measure (E m)) (v : sectionSpace hD) :=
  sectionForm 0 ∅ v - ∫ x, portion univ v.val x ^ 2 ∂σ

theorem barrier_eq (σ : Measure (E m)) {v : sectionSpace hD}
    (hu : u ∈ testFunctions D) (he : u =ᵐ[volume] v.val) :
    barrierForm σ v = DrumProof.mass u - energy u - ∫ x, u x ^ 2 ∂σ := by
  have hp : portion univ v.val = u := by
    rw [← portion_congr he,portion,Set.indicator_univ]
    exact funext (reconstruct hu)
  rw [barrierForm,section_eq 0 ∅ hu he,hp]
  simp [penaltyMass]

theorem barrier_quad (hD : MeasurableSet D) (hf : volume D ≠ ⊤)
    (σ : Measure (E m)) [IsFiniteMeasure σ] :
    Phase.QuadraticOn (fun v : core hD => barrierForm σ v.val) := by
  have hp := integral_quad (ν := σ) (portionMap hD hf MeasurableSet.univ)
    (fun v : core hD => wall_portion_mem v.property MeasurableSet.univ σ)
  simp_rw [portion_apply] at hp
  exact (form_quad hD hf 0 ∅).sub hp

theorem barrier_le (σ : Measure (E m)) (v : sectionSpace hD) :
    barrierForm σ v ≤ sectionForm (1/4) ∅ v := by
  have hh : 0 ≤ multiplier high v.val := integral_nonneg fun _ =>
    mul_nonneg (le_max_right _ _) (sq_nonneg _)
  unfold barrierForm
  refine (sub_le_self _ (integral_nonneg fun _ => sq_nonneg _)).trans ?_
  simp only [sectionForm,penaltyMass,setIntegral_empty,mul_zero,sub_zero,one_mul]
  exact sub_le_sub_left (mul_le_of_le_one_left hh (by norm_num)) _

theorem wallComparison_iff {T : FourierSpace m →ₗ[ℝ] FourierSpace m}
    {σ : Measure (E m)} {t : ℝ} :
    WallComparison hD T σ t ↔ ∀ v ∈ core hD, barrierForm σ v ≤ wallSquare hD T t v := by
  constructor
  · rintro hw v ⟨u,hu,he⟩
    rw [barrier_eq σ hu he]
    exact hw v u hu he
  · intro hw v u hu he
    rw [← barrier_eq σ hu he]
    exact hw v ⟨u,hu,he⟩

end DrumProof.Grid.Frequency
