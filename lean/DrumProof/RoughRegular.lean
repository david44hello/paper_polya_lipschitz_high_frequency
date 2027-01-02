-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.RoughCore
public import DrumProof.BoundaryOscillation
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency.Rough
open Set MeasureTheory Filter Metric
open scoped ENNReal InnerProductSpace Topology symmDiff

set_option autoImplicit false

private theorem ae_inner_sub_ne_zero {m : ℕ} (x : E m) {v : E m} (hv : v ≠ 0) :
    ∀ᵐ y ∂volume, ⟪y-x,v⟫_ℝ ≠ 0 := by
  let P := LinearMap.ker ((innerₗ (E m)).flip v)
  have hp : P ≠ ⊤ := by
    intro h
    have hm : v ∈ P := by rw [h]; exact Submodule.mem_top
    exact inner_self_ne_zero.mpr hv (show ⟪v,v⟫_ℝ = 0 from hm)
  rw [ae_iff]
  simp only [ne_eq,not_not,sub_eq_add_neg]
  exact (measure_preimage_add_right volume (-x) (P : Set (E m))).trans
    (Measure.addHaar_submodule volume P hp)

/-- Off the limiting hyperplane, membership in the moving half-space stabilizes. -/
private theorem halfspace_error_continuousAt {m : ℕ} {S : Set (E m)} (hS : MeasurableSet S)
    (x : E m) (R : ℝ) {v : E m} (hv : v ≠ 0) :
    ContinuousAt (fun w => vol (ball x R ∩ (S ∆ halfspace x w))) v := by
  let A := fun w => ball x R ∩ (S ∆ halfspace x w)
  have hm (w : E m) : MeasurableSet (A w) := by
    refine measurableSet_ball.inter (hS.symmDiff ?_)
    exact (isOpen_lt (show Continuous (fun y => ⟪y-x,w⟫_ℝ) by fun_prop)
      continuous_const).measurableSet
  have hf : volume (A v) ≠ ⊤ :=
    measure_ne_top_of_subset inter_subset_left measure_ball_lt_top.ne
  refine (ENNReal.tendsto_toReal hf).comp
    (tendsto_measure_of_ae_tendsto_indicator (𝓝 v) (hm v) hm measurableSet_ball
      measure_ball_lt_top.ne (Eventually.of_forall fun _ => inter_subset_left) ?_)
  filter_upwards [ae_inner_sub_ne_zero x hv] with y hy
  have ht : Tendsto (fun w : E m => ⟪y-x,w⟫_ℝ) (𝓝 v) (𝓝 ⟪y-x,v⟫_ℝ) :=
    (continuous_const.inner continuous_id).tendsto v
  have hs : ∀ᶠ w in 𝓝 v, y ∈ halfspace x w ↔ y ∈ halfspace x v := by
    rcases lt_or_gt_of_ne hy with hn|hp
    · filter_upwards [ht.eventually (gt_mem_nhds hn)] with w hw
      exact iff_of_true hw hn
    filter_upwards [ht.eventually (lt_mem_nhds hp)] with w hw
    exact iff_of_false (not_lt.mpr (le_of_lt hw)) (not_lt.mpr hp.le)
  filter_upwards [hs] with w hw
  simp only [A,mem_inter_iff,mem_symmDiff,hw]

/-- With the normal fixed, the local error is measurable in height and center. -/
private theorem section_halfspace_error_measurable {d : ℕ} {F : Set (E d)} (hF : IsOpen F)
    {e : E d} (f : Frame e) (R : ℝ) (v : E (d-1)) :
    Measurable (fun p : ℝ × E (d-1) =>
      vol (ball p.2 R ∩ (sectionAt F f p.1 ∆ halfspace p.2 v))) := by
  have hm := hF.measurableSet.preimage f.continuous_point.measurable
  have hs := hm.preimage (show Measurable (fun q : (ℝ × E (d-1)) × E (d-1) =>
    (q.1.1,q.2)) by fun_prop)
  have hb := (isOpen_lt (show Continuous (fun q : (ℝ × E (d-1)) × E (d-1) =>
    dist q.2 q.1.2) by fun_prop) (continuous_const (y := R))).measurableSet
  have hh := (isOpen_lt (show Continuous (fun q : (ℝ × E (d-1)) × E (d-1) =>
    ⟪q.2-q.1.2,v⟫_ℝ) by fun_prop) (continuous_const (y := 0))).measurableSet
  exact (measurable_measure_prodMk_left (ν := volume) (hb.inter (hs.symmDiff hh))).ennreal_toReal

/-- The strict error test can be checked on a countable dense set of unit normals. -/
theorem regular_measurable {d : ℕ} {F : Set (E d)} (hF : IsOpen F)
    {e : E d} (f : Frame e) (R a : ℝ) :
    MeasurableSet {p : ℝ × E (d-1) | regular (sectionAt F f p.1) R a p.2} := by
  obtain ⟨D,hc,hu,hd⟩ := TopologicalSpace.exists_countable_dense_subset
    {v : E (d-1) | ‖v‖ = 1}
  have heq : {p : ℝ × E (d-1) | regular (sectionAt F f p.1) R a p.2} =
      ⋃ v ∈ D, {p : ℝ × E (d-1) |
        vol (ball p.2 R ∩ (sectionAt F f p.1 ∆ halfspace p.2 v)) < a} := by
    ext p
    simp only [mem_ofPred_eq,mem_iUnion,exists_prop]
    constructor
    · rintro ⟨v,hv,ha⟩
      have hs : MeasurableSet (sectionAt F f p.1) :=
        (hF.measurableSet.preimage f.continuous_point.measurable).preimage
          (measurable_prodMk_left (x := p.1))
      have hn : v ≠ 0 := norm_ne_zero_iff.mp (hv.trans_ne one_ne_zero)
      have ht := halfspace_error_continuousAt hs p.2 R hn
      exact ((mem_closure_iff_frequently.mp (hd hv)).and_eventually
        (ht.tendsto.eventually (gt_mem_nhds ha))).exists
    rintro ⟨v,hv,ha⟩
    exact ⟨v,hu hv,ha⟩
  rw [heq]
  exact MeasurableSet.biUnion hc fun v _ =>
    measurableSet_lt (section_halfspace_error_measurable hF f R v) measurable_const

end DrumProof.Grid.Frequency.Rough
