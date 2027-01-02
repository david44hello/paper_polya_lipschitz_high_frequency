-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.GeomData
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

namespace Geom
open scoped Function
variable {d : ℕ} {U : Set (E d)} {e : E d} {f : Frame e} {C : ℝ}
    {ν : ℝ → Measure (E (d-1))}

private theorem Slices.portion_compl (h : Slices U f C ν)
    {A : Set (ℝ × E (d-1))} (ha : MeasurableSet A) :
    portion ν Aᶜ = fun x => portion ν univ x - portion ν A x := by
  funext x
  let _ := h.finite x
  simp only [portion, preimage_compl, preimage_univ,
    measureReal_compl (ha.preimage measurable_prodMk_left)]

private theorem Slices.portion_sum (h : Slices U f C ν)
    {s : ℕ → Set (ℝ × E (d-1))} (hd : Pairwise (Disjoint on s))
    (hs : ∀ i, MeasurableSet (s i)) (x : ℝ) :
    HasSum (fun i => portion ν (s i) x) (portion ν (⋃ i, s i) x) := by
  let _ := h.finite x
  simpa only [portion, preimage_iUnion, setIntegral_one_eq_measureReal] using
    hasSum_integral_iUnion (s := fun i => Prod.mk x ⁻¹' s i)
      (fun i => (hs i).preimage measurable_prodMk_left)
      (fun _ _ hij => Disjoint.preimage _ (hd hij))
      (integrable_const (μ := ν x) (1 : ℝ)).integrableOn

theorem Slices.borel (h : Slices U f C ν)
    {A : Set (ℝ × E (d-1))} (ha : MeasurableSet A) : Integrable (portion ν A) := by
  induction A, ha using MeasurableSet.induction_on_open with
  | isOpen A ho => exact h.integrable A ho
  | compl A ha ih =>
    rw [h.portion_compl ha]
    exact (h.integrable univ isOpen_univ).sub ih
  | iUnion s hd hs ih =>
    refine h.total.mono' ?_ (ae_of_all _ fun x => ?_)
    · refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset ℕ))
        (f := fun t x => ∑ i ∈ t, portion ν (s i) x) ?_ ?_
      · exact fun t => t.aestronglyMeasurable_fun_sum fun i _ => (ih i).1
      · exact ae_of_all _ fun x => h.portion_sum hd hs x
    · let _ := h.finite x
      rw [portion, Real.norm_of_nonneg measureReal_nonneg]
      exact measureReal_mono (subset_univ _)

theorem Coarea.borel {he : ‖e‖ = 1} {μ : Measure (E d)} [IsFiniteMeasure μ]
    {n : E d → E d} (hc : Coarea f he ν μ n) (h : Slices U f C ν)
    (hw : Integrable (weightAt n e) μ) {A : Set (ℝ × E (d-1))} (ha : MeasurableSet A) :
    (∫ x, portion ν A x) = ∫ p, (chart f he ⁻¹' A).indicator (weightAt n e) p ∂μ := by
  have hm := (chart_cont f he).measurable
  rw [integral_indicator (ha.preimage hm)]
  induction A, ha using MeasurableSet.induction_on_open with
  | isOpen A ho =>
    rw [hc A ho, integral_indicator (ho.measurableSet.preimage hm)]
  | compl A ha ih =>
    rw [h.portion_compl ha, integral_sub (h.integrable univ isOpen_univ) (h.borel ha),
      ih, preimage_compl, setIntegral_compl (ha.preimage hm) hw, hc univ isOpen_univ,
      preimage_univ, indicator_univ]
  | iUnion s hd hs ih =>
    have hsum := h.portion_sum hd hs
    have hi : Integrable (fun x => ∑' i, portion ν (s i) x) := by
      simp_rw [fun x => (hsum x).tsum_eq]
      exact h.borel (.iUnion hs)
    have hleft := hasSum_integral_of_dominated_convergence
      (F := fun i => portion ν (s i)) (f := portion ν (⋃ i, s i))
      (fun i => portion ν (s i)) (fun i => (h.borel (hs i)).1)
      (fun i => ae_of_all _ fun x => le_of_eq (Real.norm_of_nonneg measureReal_nonneg))
      (ae_of_all _ fun x => (hsum x).summable) hi (ae_of_all _ hsum)
    rw [preimage_iUnion, integral_iUnion (fun i => (hs i).preimage hm)
      (fun _ _ hij => Disjoint.preimage _ (hd hij)) hw.integrableOn, ← hleft.tsum_eq]
    exact tsum_congr ih

end Geom

end DrumProof.Grid.Frequency
