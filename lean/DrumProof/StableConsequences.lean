-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.AnchorBudget
public import DrumProof.StableRate
public import DrumProof.PlaneTubeVolume
public import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

open Slice

theorem stable_stack (hw : TangWang) {R : ℝ} {U : Set (E 3)} {e : E 3} (h : Stack U e R) :
    StableFamily U {e} := by
  obtain ⟨f⟩ := Frame.exists_frame (by decide : 1 ≤ 3) h.2.1
  apply stable_singleton (by decide) h.1 h.2.1
  intro r hr
  apply stable_of_anchor (h.1.dilate hr) h.2.1 f
  apply anchor_budget (by decide) (h.1.dilate hr) h.2.1
  refine ⟨Eventually.of_forall (bounded_slice_dilate h f hr),?_,
    fun s _ => stack_tube_integrable h f hr s,stack_tube_limit h f hr⟩
  intro s _
  filter_upwards [ae_convex_slice_dilate h f hr] with x hc
  exact plane_count hw isOpen_thickening (bounded_slice_dilate h f hr x).thickening
    (hc.thickening s)

/-- The bounded-frequency assertion needed for three-dimensional stacks.
It uses only a strict upper estimate on the stretched count. -/
theorem bounded_stack (hb : BandInput 3) (hw : TangWang) : BoundedStretchThree :=
  stable_three hb (fun _ _ _ _ h => stable_stack hw h)

theorem stable_plane (hi : LineBound)
    {U : Set (E 2)} (hU : Drum U) (hf : FinitePerimeter U) :
    StableFamily U (sphere 0 1) := by
  apply stable_directions (by decide) hU
  intro e he k hk
  obtain ⟨f⟩ := Frame.exists_frame (by decide : 1 ≤ 2) he
  let O := Planar.turn e e
  let W := dilateSet k (O ⁻¹' U)
  have hw : Drum W := (Planar.drum_preimage hU O).dilate hk
  have ha := fun r hr => plane_tube_volume hU hf O hk he f (r := r) hr
  have hb : ∀ᵐ x, Bornology.IsBounded (sectionAt W f x) := (ha 1 zero_lt_one).2.2
  apply stable_of_anchor hw he f
  apply anchor_budget (by decide) hw he
  refine ⟨hb,fun _ _ => hb.mono fun _ hx =>
    line_count hi isOpen_thickening hx.thickening.measure_lt_top.ne,fun r hr => (ha r hr).1,?_⟩
  have hh : Tendsto (fun r => vol W + 2*r*k*perimeter U) (𝓝[>] 0) (𝓝 (vol W)) := by
    simpa using ((((show Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0)
      from nhdsWithin_le_nhds).const_mul 2).mul_const k).mul_const (perimeter U)).const_add (vol W)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with r hr
    obtain ⟨hu,hv,_⟩ := section_volume hw he f
    rw [← hv]
    exact integral_mono_ae hu (ha r hr).1 (hb.mono fun _ hx =>
      measureReal_mono (self_subset_thickening hr _) hx.thickening.measure_lt_top.ne)
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (ha r hr).2.1

/-- The all-frequency conclusion of B8.4 uses the high-frequency axis
estimate and a volume-stable comparison on bounded frequency intervals. -/
theorem planar_from_axes (hb : BandInput 2) (hi : LineBound) (hh : UniformAxes 2) :
    AnisotropicPlane := stable_planar hb hh fun _ hU hf => stable_plane hi hU hf

end DrumProof.Grid.Frequency
