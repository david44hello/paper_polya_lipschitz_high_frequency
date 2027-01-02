-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.AnchorSlabs
public import DrumProof.InnerLayers
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.LongSlab
open Set MeasureTheory Metric Grid
open scoped ENNReal InnerProductSpace

variable {d m : ℕ} {e : E d}

def InballArea (m : ℕ) : Prop :=
  ∀ S : Set (E m), Body S → inradius S * surface S ≤ m * vol S

def heights (U : Set (E d)) (f : Frame e) := {x | (sectionAt U f x).Nonempty}

/-- Surface coarea in a direction and Cauchy's projection formula,
using the same surface measure and unit normal in both formulas. -/
def ProjectionFormulas (d : ℕ) : Prop :=
  ∀ (U : Set (E d)), Body U → ∀ e : E d, ‖e‖ = 1 → ∀ f : Frame e,
    Integrable (fun x => surface (sectionAt U f x)) ∧
    ∃ (μ : Measure (E d)) (a : E d → ℝ), IsFiniteMeasure μ ∧ Measurable a ∧
      (∀ᵐ x ∂μ, |a x| ≤ 1) ∧ μ.real univ = surface U ∧
      (∫ x, |a x| ∂μ) = 2 * vol (shadow U f) ∧
      (∫ x, Real.sqrt (1-(a x)^2) ∂μ) = ∫ x, surface (sectionAt U f x)

end DrumProof.LongSlab
