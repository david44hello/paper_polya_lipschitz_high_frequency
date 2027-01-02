-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.ThickSections
public import DrumProof.LayerPacking
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof
open MeasureTheory Set
open scoped ENNReal

namespace Slice
open Grid
variable {U : Set (E 2)} {e : E 2} {k r : ℝ}

/-- Transport the frame by the isometry and rescale the translation parameter. -/
private theorem transThick_dilate_preimage (O : E 2 ≃ₗᵢ[ℝ] E 2) (hk : 0 < k)
    (f : Frame e) (r : ℝ) (U : Set (E 2)) :
    ∃ g : Frame (O e), transThick f r (dilateSet k (O ⁻¹' U)) =
      dilateSet k (O ⁻¹' transThick g (r/k) U) := by
  let g : Frame (O e) := {
    trans := O.toLinearIsometry.comp f.trans
    orthogonal := fun y => (O.inner_map_map (f.trans y) e).trans (f.orthogonal y)
    onto := by
      intro x hx
      obtain ⟨w,rfl⟩ := O.surjective x
      rw [O.inner_map_map] at hx
      obtain ⟨y,hy⟩ := f.onto w hx
      exact ⟨y,congrArg O hy⟩
  }
  let v := f.trans (EuclideanSpace.single 0 1)
  have hparam (t : ℝ) : t ∈ Ioo (-(r/k)) (r/k) ↔ k*t ∈ Ioo (-r) r := by
    rw [mem_Ioo,mem_Ioo,← neg_div,div_lt_iff₀' hk,lt_div_iff₀' hk]
  refine ⟨g,?_⟩
  ext x
  have hshift (t : ℝ) : x ∈ shift (dilateSet k (O ⁻¹' U)) (t • v) ↔
      O (k⁻¹ • x) ∈ shift U ((t/k) • O v) := by
    rw [shift_preimage,shift_preimage]
    change O (k⁻¹ • (x + -(t • v))) ∈ U ↔ O (k⁻¹ • x) + -((t/k) • O v) ∈ U
    simp only [smul_add,smul_neg,smul_smul,map_add,map_neg,map_smul,div_eq_inv_mul]
  change x ∈ (⋃ t ∈ Ioo (-r) r, shift (dilateSet k (O ⁻¹' U)) (t • v)) ↔
    O (k⁻¹ • x) ∈ (⋃ t ∈ Ioo (-(r/k)) (r/k), shift U (t • O v))
  rw [mem_iUnion₂,mem_iUnion₂]
  constructor
  · rintro ⟨t,ht,hx⟩
    refine ⟨t/k,(hparam _).mpr ?_,(hshift t).mp hx⟩
    rwa [mul_div_cancel₀ _ hk.ne']
  · rintro ⟨t,ht,hx⟩
    refine ⟨k*t,(hparam t).mp ht,(hshift _).mpr ?_⟩
    rwa [mul_div_cancel_left₀ _ hk.ne']

private theorem bounded_of_finite_thickening {D : Set (E 1)} (hr : 0 < r)
    (hf : volume (Metric.thickening r D) ≠ ⊤) : Bornology.IsBounded D := by
  have hs : ∀ x ∈ D, Metric.ball x (r/2) ⊆ Metric.thickening r D := by
    intro x hx y hy
    exact Metric.mem_thickening_iff.mpr ⟨x,hx,(Metric.mem_ball.mp hy).trans (half_lt_self hr)⟩
  obtain ⟨n,c,_,hc⟩ := Frequency.pack_cover le_rfl hr hf hs
  have hb : Bornology.IsBounded (⋃ i, Metric.closedBall (c i) r) :=
    Bornology.isBounded_iUnion.mpr fun _ => Metric.isBounded_closedBall
  exact hb.subset fun x hx => mem_iUnion.mpr (hc x hx)

/-- The transverse tubes of the dilated, reoriented drum have integrable length.
Their excess volume is bounded by twice the radius times the scaled perimeter,
and almost every original section of the transformed drum is bounded. -/
theorem plane_tube_volume (hU : Drum U) (hp : FinitePerimeter U)
    (O : E 2 ≃ₗᵢ[ℝ] E 2) (hk : 0 < k) (he : ‖e‖ = 1) (f : Frame e) (hr : 0 < r) :
    let W := dilateSet k (O ⁻¹' U)
    Integrable (fun x => vol (Metric.thickening r (sectionAt W f x))) ∧
      (∫ x, vol (Metric.thickening r (sectionAt W f x))) ≤ vol W + 2*r*k*perimeter U ∧
      ∀ᵐ x, Bornology.IsBounded (sectionAt W f x) := by
  intro W
  obtain ⟨g,hg⟩ := transThick_dilate_preimage O hk f r U
  have hrk := div_pos hr hk
  obtain ⟨hf,hv⟩ := transThick_volume hU hp g hrk
  have ht : Drum (transThick g (r/k) U) := by
    obtain ⟨x,hx⟩ := hU.2.1
    refine ⟨transThick_open hU.1 g _,⟨x,?_⟩,hf⟩
    exact mem_iUnion₂.mpr ⟨0,⟨neg_lt_zero.mpr hrk,hrk⟩,x,hx,by simp⟩
  have hd : Drum (transThick f r W) := by
    unfold W
    rw [hg]
    exact (Planar.drum_preimage ht O).dilate hk
  obtain ⟨hi,hiV,hfin⟩ := section_volume hd he f
  simp_rw [section_transThick] at hi hiV hfin
  refine ⟨hi,hiV.le.trans ?_,hfin.mono fun _ hx => bounded_of_finite_thickening hr hx⟩
  have hvol (V : Set (E 2)) (ho : IsOpen V) :
      vol (dilateSet k (O ⁻¹' V)) = k^2 * vol V := by
    rw [vol_dilateSet hk,vol,O.measurePreserving.measure_preimage ho.measurableSet.nullMeasurableSet]
    rfl
  unfold W
  rw [hg,hvol _ ht.1,hvol _ hU.1]
  refine (mul_le_mul_of_nonneg_left hv (sq_nonneg k)).trans_eq ?_
  field_simp

end Slice
end DrumProof
