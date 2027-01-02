-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.RoughResults
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

namespace Geom
open Rough
open scoped symmDiff
variable {m d : ℕ} {U : Set (E d)} {e : E d} {f : Frame e} {C R a k L : ℝ}

def failures (U : Set (E d)) {e : E d} (f : Frame e) (R a k : ℝ) :
    Set (ℝ × E (d-1)) :=
  {p | ¬ Rough.regular (dilateSet k (sectionAt U f p.1)) R a (k • p.2)}

def chart (f : Frame e) (he : ‖e‖ = 1) : E d → ℝ × E (d-1) :=
  let h : Function.Surjective (f.join he) := by
    intro x
    obtain ⟨z,hz⟩ := f.point_surjective he x
    exact ⟨WithLp.toLp 2 z,hz⟩
  fun p => ((LinearIsometryEquiv.ofSurjective (f.join he) h).symm p).ofLp

theorem chart_cont (f : Frame e) (he : ‖e‖ = 1) : Continuous (chart f he) := by
  unfold chart
  fun_prop

theorem chart_point (f : Frame e) (he : ‖e‖ = 1) (p : E d) :
    f.point (chart f he p) = p := by
  let h : Function.Surjective (f.join he) := by
    intro x
    obtain ⟨z,hz⟩ := f.point_surjective he x
    exact ⟨WithLp.toLp 2 z,hz⟩
  exact (LinearIsometryEquiv.ofSurjective (f.join he) h).apply_symm_apply p

/-- The ordinary transverse variation formula for open sets is the
slicing input. Null heights can be assigned the zero measure. -/
structure Slices (U : Set (E d)) {e : E d} (f : Frame e) (C : ℝ)
    (ν : ℝ → Measure (E (d-1))) : Prop where
  finite (x : ℝ) : IsFiniteMeasure (ν x)
  bounded : ∀ᵐ x, SliceBounds (sectionAt U f x) (ν x) C
  tangent : ∀ᵐ x, ∀ᵐ y ∂ν x, ∃ n, Tangent (sectionAt U f x) y n
  integrable (A : Set (ℝ × E (d-1))) : IsOpen A → Integrable (portion ν A)
  mass : (∫ x, (ν x).real univ) = crossArea U e

def Coarea (f : Frame e) (he : ‖e‖ = 1) (ν : ℝ → Measure (E (d-1)))
    (μ : Measure (E d)) (n : E d → E d) :=
  ∀ A : Set (ℝ × E (d-1)), IsOpen A →
    (∫ x, portion ν A x) = ∫ p, (chart f he ⁻¹' A).indicator (weightAt n e) p ∂μ

theorem Slices.total {ν : ℝ → Measure (E (d-1))} (h : Slices U f C ν) :
    Integrable (fun x => (ν x).real univ) := by
  have hh := h.integrable univ isOpen_univ
  unfold portion at hh
  simpa only [preimage_univ] using hh

end Geom

end DrumProof.Grid.Frequency
