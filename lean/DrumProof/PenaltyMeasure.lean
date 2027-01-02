-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.PhysicalMesh
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid
open Set MeasureTheory Real
open scoped ENNReal

set_option autoImplicit false

variable {d : ℕ} {e : E d}

/-- On each consecutive interval, push the product of length and the
restricted transverse volume into physical space through the frame. -/
def penaltyMeasure (f : Frame e) {n : ℕ} (a : ℕ → ℝ) (S : Fin n → Set (E (d-1))) :
    Measure (E d) :=
  ∑ j : Fin n, ((volume.restrict (Ioc (a j) (a (j.val+1)))).prod
    (volume.restrict (S j))).map f.point

variable {n : ℕ} {a : ℕ → ℝ} {S : Fin n → Set (E (d-1))}
    (f : Frame e) (ha : ∀ j < n, a j < a (j+1))
    (hs : ∀ j, MeasurableSet (S j)) (hf : ∀ j, volume (S j) ≠ ⊤)

include ha hs hf

/-- The total penalty mass is the sum of the transverse volumes weighted
by their interval lengths. -/
theorem penalty_total :
    IsFiniteMeasure (penaltyMeasure f a S) ∧
      (penaltyMeasure f a S).real univ =
        ∑ j : Fin n, (a (j.val+1) - a j.val) * vol (S j) := by
  have hm : penaltyMeasure f a S univ =
      ∑ j : Fin n, ENNReal.ofReal (a (j.val+1) - a j.val) * volume (S j) := by
    rw [penaltyMeasure, sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Measure.map_apply f.continuous_point.measurable MeasurableSet.univ,
      preimage_univ, Measure.prod_restrict,
      Measure.restrict_apply' (measurableSet_Ioc.prod (hs j)), univ_inter,
      Measure.prod_prod, Real.volume_Ioc]
  have hfin : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      ENNReal.ofReal (a (j.val+1) - a j.val) * volume (S j) ≠ ⊤ :=
    fun j _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hf j)
  constructor
  · constructor
    rw [hm]
    exact (ENNReal.sum_ne_top.mpr hfin).lt_top
  · rw [Measure.real, hm, ENNReal.toReal_sum hfin]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr (ha j j.isLt).le)]
    rfl

/-- Integrate a physical observable by taking the transverse integral
first on each interval. -/
theorem penalty_integral {g : E d → ℝ} (hg : Continuous g)
    (hi : Integrable g (penaltyMeasure f a S)) :
    (∫ z, g z ∂penaltyMeasure f a S) =
      ∑ j : Fin n, ∫ t in Ioc (a j) (a (j.val+1)), ∫ y in S j, g (f.point (t,y)) := by
  let := (penalty_total f ha hs hf).1
  unfold penaltyMeasure at hi ⊢
  have h := integrable_finsetSum_measure.mp hi
  rw [integral_finsetSum_measure h]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [integral_map f.continuous_point.measurable.aemeasurable hg.aestronglyMeasurable]
  exact integral_prod (g ∘ f.point) ((h j hj).comp_measurable f.continuous_point.measurable)

/-- A uniform bound suffices for integrability against the finite penalty measure. -/
theorem penalty_integrable_of_bound {g : E d → ℝ} (hg : Continuous g)
    {C : ℝ} (hb : ∀ z, |g z| ≤ C) :
    Integrable g (penaltyMeasure f a S) := by
  let := (penalty_total f ha hs hf).1
  exact (integrable_const C).mono' hg.aestronglyMeasurable
    (ae_of_all _ fun z => by simpa only [Real.norm_eq_abs] using hb z)

end DrumProof.Grid
