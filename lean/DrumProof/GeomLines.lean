-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.GeomVertical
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

variable {μ : Measure (E d)} {n : E d → E d}

theorem Lines.vertical (hU : IsOpen U) {σ : E (d-1) → Measure ℝ}
    (h : Lines U f μ σ) : ∀ᵐ x, Vertical U f μ x := by
  filter_upwards [h.jump] with x hx
  filter_upwards [hx] with t ht
  intro A I O ha hfa hi hc hxi hti ho hsub
  obtain ⟨hint,hbd⟩ := h.upper A I O ha hi ho hsub
  let B := sectionAt U f x ∆ sectionAt U f t
  have hm : MeasurableSet B := (Slice.open_section hU f x).measurableSet.symmDiff
    (Slice.open_section hU f t).measurableSet
  have hone : IntegrableOn (fun _ => (1:ℝ)) A := integrableOn_const hfa
  have he : (∫ y in A, B.indicator (fun _ => (1:ℝ)) y) = vol (A ∩ B) := by
    rw [integral_indicator hm,Measure.restrict_restrict hm,inter_comm B A,
      setIntegral_const,smul_eq_mul,mul_one]
    rfl
  rw [← he]
  refine (integral_mono_ae (hone.indicator hm) hint ?_).trans hbd
  filter_upwards [ae_restrict_of_ae ht] with y hy
  by_cases hb : y ∈ B
  · rw [indicator_of_mem hb]
    exact hy hb I hi hc hxi hti
  rw [indicator_of_notMem hb]
  exact measureReal_nonneg

theorem weight_measurable (hn : Measurable n) (e : E d) :
    Measurable (weightAt n e) := by
  unfold weightAt proj
  fun_prop

theorem weight_bound (hn : ∀ x, ‖n x‖ = 1) (he : ‖e‖ = 1) (p : E d) :
    ‖weightAt n e p‖ ≤ 1 := by
  rw [weightAt,Real.norm_of_nonneg (norm_nonneg _)]
  exact (split_norm he (n p)).2.trans_eq (hn p)

theorem weight_integrable [IsFiniteMeasure μ] (hn : Measurable n)
    (hu : ∀ x, ‖n x‖ = 1) (he : ‖e‖ = 1) :
    Integrable (weightAt n e) μ :=
  (integrable_const (μ := μ) (1:ℝ)).mono (weight_measurable hn e).aestronglyMeasurable
    (Eventually.of_forall fun p => (weight_bound hu he p).trans_eq (norm_one : ‖(1:ℝ)‖ = 1).symm)

end Geom

end DrumProof.Grid.Frequency
