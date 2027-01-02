-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.Gaps
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Slice
open MeasureTheory Set Filter Grid Metric
open scoped ENNReal InnerProductSpace Topology

set_option autoImplicit false

variable {d : ℕ} {U : Set (E d)} {e : E d} {R k : ℝ}

/-- Transverse volume after thickening the section at height `x` by radius `r`. -/
def tubeSliceVol (U : Set (E d)) {e : E d} (f : Frame e) (r x : ℝ) : ℝ :=
  vol (thickening r (sectionAt U f x))

theorem measurable_tubeSliceVol (h : IsOpen U) (f : Frame e) (r : ℝ) :
    Measurable (tubeSliceVol U f r) := by
  let A : Set (ℝ × E (d-1)) := {p | p.2 ∈ thickening r (sectionAt U f p.1)}
  have ho : IsOpen A := by
    have heq : A = ⋃ y : E (d-1),
        (fun p : ℝ × E (d-1) => f.point (p.1,y)) ⁻¹' U ∩ (Prod.snd ⁻¹' ball y r) := by
      ext p
      simp [A,mem_thickening_iff,sectionAt,mem_ball]
    rw [heq]
    exact isOpen_iUnion fun y =>
      (h.preimage (f.continuous_point.comp (continuous_fst.prodMk continuous_const))).inter
        (isOpen_ball.preimage continuous_snd)
  exact (measurable_measure_prodMk_left (ν := volume) ho.measurableSet).ennreal_toReal

private theorem section_dilate (U : Set (E d)) (f : Frame e) (k x : ℝ) :
    sectionAt (dilateSet k U) f x = dilateSet k (sectionAt U f (k⁻¹ * x)) := by
  ext y
  simp only [sectionAt,dilateSet,mem_ofPred_eq,Frame.point,smul_add,smul_smul,map_smul]

theorem bounded_slice_dilate (h : Stack U e R) (f : Frame e) (hk : 0 < k) (x : ℝ) :
    Bornology.IsBounded (sectionAt (dilateSet k U) f x) := by
  rw [section_dilate]
  refine ((bounded_slice h f (k⁻¹ * x)).smul₀ k).subset ?_
  intro y hy
  exact ⟨k⁻¹ • y,hy,smul_inv_smul₀ hk.ne' y⟩

theorem ae_convex_slice_dilate (h : Stack U e R) (f : Frame e) (hk : 0 < k) :
    ∀ᵐ x : ℝ, Convex ℝ (sectionAt (dilateSet k U) f x) := by
  have ha := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero hk.ne')
  filter_upwards [ha.tendsto_ae.eventually h.2.2.2] with x hx
  rw [section_dilate]
  exact (convex_slice h.2.1 f hx).smul_preimage k⁻¹

private theorem stack_dilate_coords (h : Stack U e R) (f : Frame e) (hk : 0 < k)
    {x : ℝ} {y : E (d-1)} (hy : y ∈ sectionAt (dilateSet k U) f x) :
    x ∈ Ioo 0 k ∧ ‖y‖ < k * R := by
  rw [section_dilate] at hy
  have hp := h.2.2.1 (f.point (k⁻¹ * x,k⁻¹ • y)) hy
  have heq : ⟪f.point (k⁻¹ * x,k⁻¹ • y),e⟫_ℝ = k⁻¹ * x := by
    simp [Frame.point,inner_add_left,real_inner_smul_left,f.orthogonal,h.2.1]
  rw [heq] at hp
  constructor
  · simpa only [mem_Ioo,lt_inv_mul_iff₀ hk,inv_mul_lt_iff₀ hk,mul_zero,mul_one] using hp.1
  · have hu : ‖k⁻¹ • y‖ < R := by
      simpa only [Frame.point,add_sub_cancel_left,f.trans.norm_map] using hp.2
    rwa [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hk.le),inv_mul_lt_iff₀ hk] at hu

variable {U : Set (E 3)} {e : E 3}

/-- All radii up to `s` have a common integrable bound supported on the axial interval. -/
private theorem stack_tube_majorant (h : Stack U e R) (f : Frame e) (hk : 0 < k) (s : ℝ) :
    ∃ g : ℝ → ℝ, Integrable g ∧ ∀ r ≤ s, ∀ x, ‖tubeSliceVol (dilateSet k U) f r x‖ ≤ g x := by
  let C := vol (ball (0 : E 2) (s + k * R))
  refine ⟨(Ioo 0 k).indicator (fun _ => C),
    (integrableOn_const (by simp : volume (Ioo (0:ℝ) k) ≠ ⊤) (C := C)).integrable_indicator
      measurableSet_Ioo,?_⟩
  intro r hr x
  unfold tubeSliceVol
  rw [Real.norm_of_nonneg (vol_nonneg _)]
  by_cases hx : x ∈ Ioo 0 k
  · rw [indicator_of_mem hx]
    have hs : sectionAt (dilateSet k U) f x ⊆ ball 0 (k * R) := by
      intro y hy
      rw [mem_ball,dist_zero_right]
      exact (stack_dilate_coords h f hk hy).2
    exact measureReal_mono ((thickening_mono hr _).trans
      ((thickening_subset_of_subset s hs).trans (thickening_ball _ _ _))) measure_ball_lt_top.ne
  · have he : sectionAt (dilateSet k U) f x = ∅ :=
      eq_empty_of_forall_notMem fun _ hy => hx (stack_dilate_coords h f hk hy).1
    simp [he,hx,vol]

theorem stack_tube_integrable (h : Stack U e R) (f : Frame e) (hk : 0 < k) (r : ℝ) :
    Integrable (tubeSliceVol (dilateSet k U) f r) := by
  obtain ⟨g,hg,hb⟩ := stack_tube_majorant h f hk r
  exact hg.mono' (measurable_tubeSliceVol (h.1.dilate hk).1 f r).aestronglyMeasurable
    (Eventually.of_forall (hb r le_rfl))

theorem stack_tube_limit (h : Stack U e R) (f : Frame e) (hk : 0 < k) :
    Tendsto (fun r => ∫ x, tubeSliceVol (dilateSet k U) f r x) (𝓝[>] 0)
      (𝓝 (vol (dilateSet k U))) := by
  obtain ⟨g,hg,hb⟩ := stack_tube_majorant h f hk 1
  rw [← (section_volume (h.1.dilate hk) h.2.1 f).2.1]
  refine tendsto_integral_filter_of_dominated_convergence
    (F := tubeSliceVol (dilateSet k U) f) (f := fun x => vol (sectionAt (dilateSet k U) f x))
    g (Eventually.of_forall fun r =>
      (measurable_tubeSliceVol (h.1.dilate hk).1 f r).aestronglyMeasurable) ?_ hg ?_
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with r hr
    exact Eventually.of_forall (hb r (le_of_lt hr))
  · filter_upwards [ae_convex_slice_dilate h f hk] with x hc
    have hs := bounded_slice_dilate h f hk x
    have ht := tendsto_measure_thickening (μ := volume) (s := sectionAt (dilateSet k U) f x)
      ⟨1,zero_lt_one,hs.thickening.measure_lt_top.ne⟩
    rw [measure_closure_of_null_frontier (hc.addHaar_frontier volume)] at ht
    exact (ENNReal.tendsto_toReal hs.measure_lt_top.ne).comp ht

end DrumProof.Slice
