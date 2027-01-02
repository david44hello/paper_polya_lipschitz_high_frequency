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

/-- A positive measure of heights have transverse volume at most the
average obtained from the enlarged ball. -/
theorem ball_average {d : ℕ} {e : E d} (he : ‖e‖ = 1) (f : Frame e) {A : Set (E d)}
    (ha : MeasurableSet A) {R s : ℝ} (hR : 0 < R) (hs : 0 < s) (hs' : s ≤ 1) :
    ∃ᶠ t in ae (volume.restrict (Ioo (-s) s)),
      vol (ball (0 : E (d-1)) R ∩ sectionAt A f t) ≤ vol (ball (0 : E d) (R+1) ∩ A)/(2*s) := by
  let B := ball (0 : E d) (R+1) ∩ A
  let Q := f.point ⁻¹' B
  let g := fun t => vol (sectionAt B f t)
  have hb : MeasurableSet B := measurableSet_ball.inter ha
  have hq : MeasurableSet Q := hb.preimage f.continuous_point.measurable
  have hv : (volume.prod volume) Q = volume B :=
    (f.measure_preserving he).measure_preimage hb.nullMeasurableSet
  have hf := hv.trans_ne (measure_ne_top_of_subset inter_subset_left measure_ball_lt_top.ne)
  have hi : Integrable g := Measure.integrable_measure_prodMk_left hq hf
  have heq : (∫ t, g t) = vol B :=
    (integral_toReal (measurable_measure_prodMk_left hq).aemeasurable
      (Measure.ae_measure_lt_top hq hf)).trans
        (congrArg ENNReal.toReal ((Measure.prod_apply hq).symm.trans hv))
  have hle : (∫ t in Ioo (-s) s, g t) ≤ vol B :=
    (setIntegral_le_integral hi (ae_of_all _ fun _ => vol_nonneg _)).trans_eq heq
  have hpos : volume (Ioo (-s) s) ≠ 0 :=
    (isOpen_Ioo.measure_pos _ ⟨0,neg_lt_zero.mpr hs,hs⟩).ne'
  have hav := measure_le_setAverage_pos hpos (by simp) (hi.integrableOn (s := Ioo (-s) s))
  rw [frequently_ae_iff,Measure.restrict_apply' measurableSet_Ioo]
  refine ne_of_gt (hav.trans_le (measure_mono ?_))
  intro t ht
  obtain ⟨ht,hm⟩ := ht
  refine ⟨?_,ht⟩
  rw [setAverage_eq,volume_real_Ioo_of_le (neg_le_self hs.le),sub_neg_eq_add,
    ← two_mul,smul_eq_mul,inv_mul_eq_div] at hm
  refine le_trans ?_ (hm.trans (div_le_div_of_nonneg_right hle (by positivity)))
  have hfin : volume (sectionAt B f t) ≠ ⊤ := by
    refine measure_ne_top_of_subset (show sectionAt B f t ⊆ sectionAt (ball 0 (R+1)) f t
      from fun _ hy => hy.1) ?_
    rw [Slice.section_ball he f (add_pos hR zero_lt_one)]
    exact measure_ball_lt_top.ne
  refine measureReal_mono ?_ hfin
  intro y hy
  refine ⟨mem_ball_zero_iff.mpr ?_,hy.2⟩
  change ‖t • e + f.trans y‖ < R+1
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_smul,Real.norm_eq_abs,he,mul_one,f.trans.norm_map,add_comm]
  exact add_lt_add (mem_ball_zero_iff.mp hy.1) ((abs_lt.mpr ht).trans_le hs')

end Geom

end DrumProof.Grid.Frequency
