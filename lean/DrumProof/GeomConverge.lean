-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.GeomTrace
public import DrumProof.GeomWindow
public import DrumProof.GeomNull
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

/-- Transversality only requires a lower bound on the projected normal.
No convergence assumption on the coordinate frames is necessary. -/
theorem eventually_regular (ho : IsOpen U) (hr : 0 < R) (ha : 0 < a)
    (ht : Tangent U p (n p)) (hl : PlaneLimit μ p (n p))
    (he : ‖e‖ = 1) (hp : weightAt n e p ≠ 0)
    (hu : ∀ i, ‖u i‖ = 1) (he' : Tendsto u atTop (𝓝 e))
    (hk : Tendsto r atTop atTop) (g : ∀ i, Frame (u i))
    (hv : ∀ i, weightAt n (u i) p ≠ 0 → Vertical U (g i) μ (chart (g i) (hu i) p).1) :
    ∀ᶠ i in atTop, chart (g i) (hu i) p ∉ failures U (g i) R a (r i) := by
  have hq : 0 < weightAt n e p := lt_of_le_of_ne (norm_nonneg _) hp.symm
  have hq' : proj e (n p) ≠ 0 := norm_ne_zero_iff.mp hp
  have hw : Continuous (fun x => weightAt n x p) := by unfold weightAt proj; fun_prop
  have hlow := ((hw.tendsto e).comp he').eventually (lt_mem_nhds (half_lt_self hq))
  have hR : 0 < R+1 := by positivity
  have hδ : 0 < a/3 := by positivity
  obtain ⟨s₁,hs₁,hstrip⟩ := plane_strip (d-1) hr (half_pos hq) hδ
  obtain ⟨s₂,hs₂,hsmall⟩ := hl.window_small he hq' hR hδ
  let s := min 1 (min s₁ s₂)
  have hs : 0 < s := by unfold s; positivity
  have hs' : s ≤ 1 := min_le_left _ _
  have hlim := (ht.2 (R+1) hR).comp hk
  have hb := hlim.eventually (gt_mem_nhds (show 0 < a/3 * (2*s) by positivity))
  filter_upwards [hlow,hk.eventually (eventually_gt_atTop 0),hb,
    (hk.prodMk he').eventually hsmall] with i hi hki he₁ he₂
  change weightAt n e p / 2 < weightAt n (u i) p at hi
  have hpos := (half_pos hq).trans hi
  obtain ⟨v,hv',hp'⟩ := projected (hu i) (g i) (n p)
  have hv₀ : 0 < ‖v‖ := hpos.trans_eq hv'.symm
  have hunit : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hv₀.ne']
  apply section_regular (hu i) (g i) hunit hki
  refine lt_of_le_of_lt (trace_estimate ho (hu i) (g i) (hv i hpos.ne') ht.1 hr
    hki hs hs' hv₀ hp') ?_
  have hsmall' := he₂ s ((min_le_right _ _).trans (min_le_right _ _))
  have hvol := (div_lt_iff₀ (show 0 < 2*s by positivity)).mpr he₁
  have herror := hstrip v (hi.le.trans_eq hv'.symm)
  have h₃ : vol (ball (0:E (d-1)) R ∩ {y | |⟪y,v⟫_ℝ| ≤ s}) < a/3 := by
    refine lt_of_le_of_lt (measureReal_mono ?_
      (measure_ne_top_of_subset inter_subset_left measure_ball_lt_top.ne)) herror
    intro y hy
    have hle : s ≤ s₁ := (min_le_right _ _).trans (min_le_left _ _)
    exact ⟨hy.1,show |⟪y,v⟫_ℝ| ≤ s₁ from le_trans (show |⟪y,v⟫_ℝ| ≤ s from hy.2) hle⟩
  exact (add_lt_add (add_lt_add hsmall' hvol) h₃).trans_eq (by ring)

end Geom

end DrumProof.Grid.Frequency
