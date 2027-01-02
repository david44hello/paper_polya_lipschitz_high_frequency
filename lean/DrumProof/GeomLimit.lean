-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.GeomConverge
public import DrumProof.GeomFixed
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

variable {μ : Measure (E d)} [IsFiniteMeasure μ] {n : E d → E d}
    {p : E d} {u : ℕ → E d} {r : ℕ → ℝ}

def badWeight (n : E d → E d) (U : Set (E d)) {e : E d} (he : ‖e‖ = 1)
    (f : Frame e) (R a k : ℝ) :=
  (chart f he ⁻¹' failures U f R a k).indicator (weightAt n e)

theorem Surface.limit (h : Surface U C μ n) (ho : IsOpen U)
    (hr : 0 < R) (ha : 0 < a) (he : ‖e‖ = 1) (hu : ∀ i, ‖u i‖ = 1)
    (he' : Tendsto u atTop (𝓝 e)) (hk : Tendsto r atTop atTop) (g : ∀ i, Frame (u i)) :
    Tendsto (fun i => ∫ p, badWeight n U (hu i) (g i) R a (r i) p ∂μ) atTop (𝓝 0) := by
  classical
  have hfull := ae_all_iff.mpr (fun i => h.ae_vertical ho (hu i) (g i))
  rw [← show (∫ _ : E d, (0:ℝ) ∂μ) = 0 by simp]
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun i => badWeight n U (hu i) (g i) R a (r i)) (f := fun _ => 0)
    (fun _ => 1) ?_ ?_ (integrable_const _) ?_
  · filter_upwards [hk.eventually (eventually_gt_atTop (0:ℝ))] with i hi
    have hs := (failures_measurable ho (hu i) (g i) R a hi).preimage
      (chart_cont (g i) (hu i)).measurable
    exact ((weight_measurable h.normal _).indicator hs).aestronglyMeasurable
  · refine Eventually.of_forall fun i => Eventually.of_forall fun p => ?_
    unfold badWeight
    rw [indicator_apply]
    split
    · exact weight_bound h.unit (hu i) p
    simp
  filter_upwards [h.tangent,hfull] with p hpt hp
  by_cases hz : weightAt n e p = 0
  · have hw : Continuous (fun x => weightAt n x p) := by unfold weightAt proj; fun_prop
    have ht : Tendsto (fun i => weightAt n (u i) p) atTop (𝓝 0) :=
      by simpa only [Function.comp_def,hz] using ((hw.tendsto e).comp he')
    refine squeeze_zero_norm (fun i => ?_) ht
    unfold badWeight
    rw [indicator_apply]
    split
    · exact le_of_eq (Real.norm_of_nonneg (norm_nonneg _))
    rw [norm_zero]
    exact norm_nonneg _
  have ht := eventually_regular ho hr ha hpt.1 hpt.2 he hz hu he' hk g hp
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [ht] with i hi
  exact (indicator_of_notMem (show p ∉ chart (g i) (hu i) ⁻¹'
    failures U (g i) R a (r i) from hi) _).symm

theorem Surface.good (h : Surface U C μ n) (hd : 2 ≤ d) (hU : Drum U)
    (he : ‖e‖ = 1) (f : Frame e) (hk : 0 < k) (hl : 0 < L) {δ : ℝ}
    (hb : (∫ p, badWeight n U he f R a k p ∂μ) ≤ δ*crossArea U e) :
    Typical (dilateSet k (stretch U e L)) f C R a (areaScale U e L k)
      (δ * areaScale U e L k) := by
  obtain ⟨ν,hs,hc⟩ := h.coarea e he f
  have hm := failures_measurable hU.1 he f R a hk
  have hw := weight_integrable (μ := μ) h.normal h.unit he
  exact hs.scaled hd hU he hk hl (hs.borel hm) ((hc.borel hs hw hm).trans_le hb)

end Geom

end DrumProof.Grid.Frequency
