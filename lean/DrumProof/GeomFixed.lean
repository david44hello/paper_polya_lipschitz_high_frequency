-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.GeomScale
public import DrumProof.GeomBorel
public import DrumProof.GeomTangent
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

variable {ν : ℝ → Measure (E (d-1))}

/-- Transverse slicing for finite transverse variation. For almost every
height the section satisfies the BV translation and relative isoperimetric
bounds, with half-space tangents almost everywhere for its measure. -/
def SectionFacts (d : ℕ) (C : ℝ) : Prop :=
  ∀ U : Set (E d), Drum U → ∀ e : E d, ‖e‖ = 1 → BddAbove (crossFluxes U e) →
    ∀ f : Frame e, ∃ ν, Slices U f C ν

/-- At a fixed original height, the half-space error tends to zero
outside a set of vanishing sectional perimeter. -/
theorem slice_limit {F : Set (E m)} (ho : IsOpen F)
    (μ : Measure (E m)) [IsFiniteMeasure μ]
    (ht : ∀ᵐ y ∂μ, ∃ n, Tangent F y n) (hr : 0 < R) (ha : 0 < a) :
    Tendsto (fun k : ℝ => μ.real {y | ¬ Rough.regular (dilateSet k F) R a (k • y)})
      atTop (𝓝 0) := by
  let A := fun k : ℝ => {y | ¬ Rough.regular (dilateSet k F) R a (k • y)}
  have hA (k : ℝ) (hk : 0 < k) : MeasurableSet (A k) :=
    (slice_failures ho R a hk).preimage (show Measurable (fun x : E m => k • x) by fun_prop)
  have hlim : Tendsto (fun k => ∫ y, (A k).indicator (fun _ => (1:ℝ)) y ∂μ)
      atTop (𝓝 (∫ _ : E m, (0:ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (F := fun k => (A k).indicator (fun _ => (1:ℝ))) (f := fun _ => 0)
      (fun _ => 1) ?_ ?_ (integrable_const _) ?_
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with k hk
      exact aestronglyMeasurable_const.indicator (hA k hk)
    · refine Eventually.of_forall fun k => Eventually.of_forall fun y => ?_
      by_cases hy : y ∈ A k <;> simp [hy]
    filter_upwards [ht] with y hy
    obtain ⟨n,hn⟩ := hy
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hn.eventually hr ha] with k hk
    exact (indicator_of_notMem (show y ∉ A k from not_not.mpr hk) _).symm
  rw [integral_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with k hk
  rw [integral_indicator (hA k hk),setIntegral_const,smul_eq_mul,mul_one]

theorem Slices.fixed_limit (hU : Drum U) (he : ‖e‖ = 1) (h : Slices U f C ν)
    (hr : 0 < R) (ha : 0 < a) :
    Tendsto (fun k => ∫ x, portion ν (failures U f R a k) x) atTop (𝓝 0) := by
  rw [← integral_zero ℝ ℝ (μ := (volume : Measure ℝ))]
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun k => portion ν (failures U f R a k)) (f := fun _ => 0)
    (fun x => (ν x).real univ) ?_ ?_ h.total ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with k hk
    exact (h.borel (failures_measurable hU.1 he f R a hk)).aestronglyMeasurable
  · refine Eventually.of_forall fun k => Eventually.of_forall fun x => ?_
    let _ := h.finite x
    rw [portion,Real.norm_of_nonneg measureReal_nonneg]
    exact measureReal_mono (subset_univ _) (measure_ne_top _ _)
  filter_upwards [h.tangent] with x hx
  let _ := h.finite x
  exact slice_limit (Slice.open_section hU.1 f x) (ν x) hx hr ha

theorem fixed_typical (hd : 2 ≤ d) (hs : SectionFacts d C) : TypicalAxes d FixedAxes C := by
  rintro R a δ hr ha hδ U S ⟨hU,e,rfl,he,hb⟩
  obtain ⟨f⟩ := Frame.exists_frame (by omega : 1 ≤ d) he
  obtain ⟨ν,h⟩ := hs U hU e he hb f
  have hh := (h.fixed_limit hU he hr ha).eventually
    (gt_mem_nhds (mul_pos hδ (cross_positive hd hU he hb)))
  obtain ⟨k₀,hk₀⟩ := eventually_atTop.1 (hh.and (eventually_gt_atTop (0:ℝ)))
  refine ⟨k₀,(hk₀ _ le_rfl).2,?_⟩
  rintro e' he' k L hk hl
  obtain rfl := mem_singleton_iff.mp he'
  obtain ⟨hbad,hk'⟩ := hk₀ k hk
  exact ⟨f,h.scaled hd hU he hk' hl
    (h.borel (failures_measurable hU.1 he f R a hk')) (le_of_lt hbad)⟩

theorem fixed (hd : 2 ≤ d) (hc : 0 < C) (hs : SectionFacts d C) :
    SeparatedPackets d FixedAxes :=
  fixed_packets hd hc (fixed_typical hd hs)

end Geom

end DrumProof.Grid.Frequency
