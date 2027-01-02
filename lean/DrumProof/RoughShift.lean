-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.BoundaryOscillation
public import DrumProof.BoundaryScale
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory
open scoped ENNReal symmDiff

set_option autoImplicit false

namespace Rough

variable {d : ℕ} {F U : Set (E d)} {e : E d}

/-- A transverse translation preserves heights, so its change in volume is
the integral of the changes in the individual sections. -/
theorem shift_slices (hF : Drum F) (he : ‖e‖ = 1) (f : Frame e) (q : E (d-1)) :
    Integrable (fun x => change (sectionAt F f x) q) ∧
      (∫ x, change (sectionAt F f x) q) = change F (f.trans q) := by
  let A := f.point ⁻¹' (F ∆ shift F (f.trans q))
  have ht : MeasurableSet (shift F (f.trans q)) := by
    rw [shift_preimage]
    exact hF.1.measurableSet.preimage (measurable_id.add measurable_const)
  have hm := hF.1.measurableSet.symmDiff ht
  have ha : MeasurableSet A := hm.preimage f.continuous_point.measurable
  have hvol : (volume.prod volume) A = volume (F ∆ shift F (f.trans q)) :=
    (f.measure_preserving he).measure_preimage hm.nullMeasurableSet
  have hf := hvol.trans_ne (measure_ne_top_of_subset symmDiff_subset_union
    (measure_union_ne_top hF.2.2 (shift_finite hF.2.2 _)))
  have hslice (x : ℝ) : sectionAt F f x ∆ shift (sectionAt F f x) q = Prod.mk x ⁻¹' A := by
    rw [shift_preimage]
    ext y
    simp only [A,sectionAt,mem_symmDiff,mem_preimage,mem_ofPred_eq,f.translate_normal,
      sub_eq_add_neg]
  simp_rw [change,hslice]
  refine ⟨Measure.integrable_measure_prodMk_left ha hf,?_⟩
  exact (integral_toReal (measurable_measure_prodMk_left ha).aemeasurable
    (Measure.ae_measure_lt_top ha hf)).trans
      (congrArg ENNReal.toReal ((Measure.prod_apply ha).symm.trans hvol))

/-- Axial stretching fixes the transverse displacement, while dilation
rescales it by the inverse factor when pulled back to the original set. -/
theorem shift_scale : (hU : Drum U) → (he : ‖e‖ = 1) → (f : Frame e) →
    ∀ {k L : ℝ}, (hk : 0 < k) → (hL : 0 < L) → ∀ q : E (d-1),
    change (dilateSet k (stretch U e L)) (f.trans q) =
      k^d * L * change U (k⁻¹ • f.trans q) := by
  intro _ he f k L hk hL q
  rw [change_dilate hk,mul_assoc,← change_stretch U he hL,map_smul,
    dilation_orthogonal (f.orthogonal q)]

/-- Stretching and dilation multiply the height by kL and the transverse
coordinates by k. -/
theorem section_scale (he : ‖e‖ = 1) (f : Frame e) {k L : ℝ} :
    (hk : 0 < k) → (hL : 0 < L) → ∀ x : ℝ,
    sectionAt (dilateSet k (stretch U e L)) f x = dilateSet k (sectionAt U f ((k*L)⁻¹ * x)) := by
  intro _ hL x
  rw [← stretch_section he hL f U, mul_inv_rev, mul_assoc, mul_inv_cancel_left₀ hL.ne']
  ext y
  simp only [sectionAt,dilateSet,mem_ofPred_eq,Frame.point,smul_add,smul_smul,map_smul]

end Rough

end DrumProof.Grid.Frequency
