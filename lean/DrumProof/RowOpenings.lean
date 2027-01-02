-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.RowFamily
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

set_option autoImplicit false

/-- Section masses for a finite transverse measure are integrable on any bounded slab. -/
theorem row_openings_integrable {d : ℕ} {F : Set (E d)} {e : E d}
    {K : Set (E (d-1))} (hF : IsOpen F) (f : Frame e) (hK : IsOpen K)
    (σ : Measure (E (d-1))) [IsFiniteMeasure σ] (a b : ℝ) :
    IntegrableOn (fun y => σ.real (K ∪ sectionAt F f y)) (Ioc a b) := by
  have hk : MeasurableSet ((Prod.snd : ℝ × E (d-1) → E (d-1)) ⁻¹' K) :=
    hK.measurableSet.preimage measurable_snd
  have hs := hk.union (hF.measurableSet.preimage f.continuous_point.measurable)
  have hm : Measurable (fun y => σ.real (K ∪ sectionAt F f y)) :=
    (measurable_measure_prodMk_left (ν := σ) hs).ennreal_toReal
  refine IntegrableOn.of_bound (by simp) hm.aestronglyMeasurable (σ.real univ) ?_
  filter_upwards with y
  rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
  exact measureReal_mono (subset_univ _) (measure_ne_top σ _)

variable {n : ℕ} {F : Set (E (n+2))} {e : E (n+2)} {H : ℝ} {k : ℤ}

theorem leftFace_finite (H : ℝ) (p : Row n) : IsFiniteMeasure (leftFace H p) := by
  let _ : IsFiniteMeasure (volume.restrict (baseCube H p)) :=
    isFiniteMeasure_restrict.mpr (cube_finite (d := n+1) H (fun i => p.1 i.succ))
  unfold leftFace
  infer_instance

/-- After swapping axes, integration along the slab recovers exactly the
occupied part of the original cube at the left endpoint of the row. -/
theorem leftFace_integral (hF : IsOpen F) (f : Frame e) (he : ‖e‖ = 1)
    (H : ℝ) (p : Row n) (hp : p.1 0 = k) :
    (∫ y in Ioc (H*k) (H*(k+1)),
      (leftFace H p).real (sectionAt F (f.swap he (firstAxis_norm n)) y)) =
        occupied F f H p.1 (sInf p.2) := by
  let x := sInf p.2
  let g := firstFrame n
  let A : Set (ℝ × E n) := (fun q => f.point (x,g.point q)) ⁻¹' F
  let B := {v ∈ cube (d := n+2) H p.1 | f.point (x,v) ∈ F}
  have hA : MeasurableSet A := hF.measurableSet.preimage
    (f.continuous_point.measurable.comp (measurable_const.prodMk g.continuous_point.measurable))
  have hB : MeasurableSet B := (occupied_open hF f H p.1 x).measurableSet
  have hset : A ∩ (Ioo (H*k) (H*(k+1)) ×ˢ baseCube H p) = g.point ⁻¹' B := by
    ext ⟨y,z⟩
    change (f.point (x,g.point (y,z)) ∈ F ∧
      y ∈ Ioo (H*k) (H*(k+1)) ∧ z ∈ baseCube H p) ↔
      (firstFrame n).point (y,z) ∈ cube (d := n+2) H p.1 ∧ f.point (x,g.point (y,z)) ∈ F
    rw [firstFrame_point_mem_cube, hp, and_comm]
    rfl
  let ν := volume.restrict (baseCube H p)
  let _ : IsFiniteMeasure ν :=
    isFiniteMeasure_restrict.mpr (cube_finite (d := n+1) H (fun i => p.1 i.succ))
  have hface (y : ℝ) : leftFace H p (sectionAt F (f.swap he (firstAxis_norm n)) y) =
      ν (Prod.mk y ⁻¹' A) := by
    have hm : Measurable (fun z : E n => g.point (x,z)) :=
      g.continuous_point.measurable.comp (measurable_const.prodMk measurable_id)
    refine (Measure.map_apply (μ := ν) hm
      (Slice.open_section hF (f.swap he (firstAxis_norm n)) y).measurableSet).trans ?_
    apply congrArg ν
    ext z
    change (f.swap he (firstAxis_norm n)).point (y,g.point (x,z)) ∈ F ↔
      f.point (x,g.point (y,z)) ∈ F
    exact (congrArg (· ∈ F) (f.swap_point he (firstAxis_norm n) g x y z)).to_iff
  have hm := measurable_measure_prodMk_left (ν := ν) hA
  rw [integral_Ioc_eq_integral_Ioo]
  simp_rw [Measure.real, hface]
  rw [integral_toReal hm.aemeasurable (Eventually.of_forall fun y => measure_lt_top ν _),
    ← Measure.prod_apply hA, Measure.prod_restrict, Measure.restrict_apply hA, hset]
  exact congrArg ENNReal.toReal
    ((g.measure_preserving (firstAxis_norm n)).measure_preimage hB.nullMeasurableSet)

/-- A measure dominated by the left faces charges at most the sum of the
endpoint occupancies when its mass on the fixed core vanishes. -/
theorem row_openings_le (hF : IsOpen F) (f : Frame e) (he : ‖e‖ = 1)
    {s : Finset (Row n)} (hs : ∀ p ∈ s, p.1 0 = k)
    {K : Set (E (n+1))} (hK : IsOpen K) {σ : Measure (E (n+1))} [IsFiniteMeasure σ]
    (hzero : σ.real K = 0) (hσ : σ ≤ ∑ p ∈ s, leftFace H p) :
    (∫ y in Ioc (H*k) (H*(k+1)), σ.real (K ∪ sectionAt F (f.swap he (firstAxis_norm n)) y)) ≤
      ∑ p ∈ s, occupied F f H p.1 (sInf p.2) := by
  let g := f.swap he (firstAxis_norm n)
  let S := sectionAt F g
  let u := fun (p : Row n) (y : ℝ) => (leftFace H p).real (S y)
  have hi : ∀ p ∈ s, IntegrableOn (u p) (Ioc (H*k) (H*(k+1))) := by
    intro p _
    let _ := leftFace_finite H p
    simpa only [empty_union] using
      row_openings_integrable hF g isOpen_empty (leftFace H p) (H*k) (H*(k+1))
  refine (integral_mono (row_openings_integrable hF g hK σ (H*k) (H*(k+1)))
    (integrable_finsetSum s hi) ?_).trans_eq ?_
  · intro y
    have hf : ∀ p ∈ s, leftFace H p (S y) ≠ ⊤ := by
      intro p _
      let _ := leftFace_finite H p
      exact measure_ne_top _ _
    have hle := hσ (S y)
    rw [sum_apply] at hle
    refine (measureReal_union_le K (S y)).trans ?_
    rw [hzero, zero_add]
    have ht := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hf) hle
    rw [ENNReal.toReal_sum hf] at ht
    exact ht
  · rw [integral_finsetSum s hi]
    exact Finset.sum_congr rfl fun p hp => leftFace_integral hF f he H p (hs p hp)

end DrumProof.Grid.Frequency
