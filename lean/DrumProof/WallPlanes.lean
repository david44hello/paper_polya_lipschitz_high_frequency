-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.BarrierStrip
public import DrumProof.Frame
public import DrumProof.AxialSections
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory
open scoped ENNReal

set_option autoImplicit false

variable {m : ℕ} {e : E m}

/-- Transverse volume on each wall, pushed into physical space. -/
def planes (f : Frame e) (X : Finset ℝ) (A : ℝ → Set (E (m-1))) : Measure (E m) :=
  ∑ x ∈ X, Measure.map (fun z => f.point (x,z)) (volume.restrict (A x))

/-- The walls met by the line through the transverse coordinate z. -/
def heights (X : Finset ℝ) (A : ℝ → Set (E (m-1))) (z : E (m-1)) : Finset ℝ := by
  classical
  exact X.filter fun x => z ∈ A x

variable (f : Frame e) {X : Finset ℝ} {A : ℝ → Set (E (m-1))}

private theorem measurable_plane (x : ℝ) :
    Measurable (fun z : E (m-1) => f.point (x,z)) :=
  f.continuous_point.measurable.comp (measurable_const.prodMk measurable_id)

theorem planes_total (hf : ∀ x ∈ X, volume (A x) ≠ ⊤) :
    IsFiniteMeasure (planes f X A) ∧
      (planes f X A).real univ = ∑ x ∈ X, vol (A x) := by
  have hm : planes f X A univ = ∑ x ∈ X, volume (A x) := by
    rw [planes, sum_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Measure.map_apply (measurable_plane f x) MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter]
  constructor
  · constructor
    rw [hm]
    exact (ENNReal.sum_ne_top.mpr hf).lt_top
  · rw [Measure.real, hm, ENNReal.toReal_sum hf]
    rfl

/-- Express the varying list of wall heights as a sum over the fixed set X. -/
theorem edgeMass_heights (X : Finset ℝ) (A : ℝ → Set (E (m-1))) (g : E m → ℝ) :
    Barrier.edgeMass (heights X A) (fun z t => g (f.point (t,z))) =
      fun z => ∑ x ∈ X, (A x).indicator (fun y => g (f.point (x,y)) ^ 2) z := by
  classical
  funext z
  rw [Barrier.edgeMass, Finset.sum_coe_sort _ (fun x => g (f.point (x,z)) ^ 2),
    heights, Finset.sum_filter]
  simp only [Set.indicator]

/-- Integrating the square on the walls is the transverse integral of the
sum of squared values at all heights on each line. -/
theorem planes_integral (hs : ∀ x ∈ X, MeasurableSet (A x)) {g : E m → ℝ}
    (hg : Continuous g) (hi : Integrable (fun x => g x ^ 2) (planes f X A)) :
    AEStronglyMeasurable (Barrier.edgeMass (heights X A)
      (fun z t => g (f.point (t,z)))) volume ∧
    (∫ x, g x ^ 2 ∂(planes f X A)) =
      ∫ z, Barrier.edgeMass (heights X A) (fun z t => g (f.point (t,z))) z := by
  unfold planes at hi ⊢
  have h := integrable_finsetSum_measure.mp hi
  have hw : ∀ x ∈ X, Integrable ((A x).indicator (fun z => g (f.point (x,z)) ^ 2)) := by
    intro x hx
    apply (integrable_indicator_iff (hs x hx)).mpr
    exact (h x hx).comp_measurable (measurable_plane f x)
  rw [edgeMass_heights]
  refine ⟨(integrable_finsetSum X hw).aestronglyMeasurable, ?_⟩
  rw [integral_finsetSum_measure h, integral_finsetSum X hw]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [integral_indicator (hs x hx)]
  exact integral_map (f := fun y => g y ^ 2) (measurable_plane f x).aemeasurable
    (hg.pow 2).aestronglyMeasurable

end DrumProof.Grid.Frequency
