-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.Perimeter
public import Mathlib.MeasureTheory.Measure.ContinuousPreimage
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof
open MeasureTheory Set Filter
open scoped symmDiff ENNReal InnerProductSpace Topology

variable {d : ℕ} {U V : Set (E d)}

theorem shift_preimage (U : Set (E d)) (q : E d) :
    shift U q = (fun x => x + -q) ⁻¹' U := by
  ext x
  simp [shift, Set.image_add_right]

theorem shift_finite (h : volume U ≠ ⊤) (q : E d) : volume (shift U q) ≠ ⊤ := by
  rwa [measure_shift]

theorem vol_shift_diff (U V : Set (E d)) (q : E d) :
    vol (shift U q ∆ shift V q) = vol (U ∆ V) := by
  have he : shift U q ∆ shift V q = shift (U ∆ V) q := by
    simp only [shift_preimage, preimage_symmDiff]
  rw [he,vol,measure_shift]
  rfl

theorem vol_triangle (hv : volume V ≠ ⊤) (hu : volume U ≠ ⊤) (W : Set (E d)) :
    vol (U ∆ W) ≤ vol (U ∆ V) + vol (V ∆ W) :=
  measureReal_symmDiff_le W hu hv

/-- The error from replacing a set costs twice its symmetric difference, uniformly in q. -/
theorem change_transfer (hu : volume U ≠ ⊤) (hv : volume V ≠ ⊤) (q : E d) :
    change U q ≤ change V q + 2 * vol (U ∆ V) := by
  have a := vol_triangle hv hu (shift U q)
  have b := vol_triangle (shift_finite hv q) hv (shift U q)
  rw [vol_shift_diff, symmDiff_comm V U] at b
  unfold change
  linarith

theorem change_continuous (ho : IsOpen U) (hv : volume U ≠ ⊤) : Continuous (change U) := by
  let T : C(E d × E d, E d) := ⟨fun p => p.2 + -p.1, by fun_prop⟩
  let F := T.curry
  have hm (q : E d) : MeasurePreserving (F q) volume volume :=
    measurePreserving_add_right volume (-q)
  refine continuous_iff_continuousAt.mpr fun q => ?_
  have hs := tendsto_measure_symmDiff_preimage_nhds_zero (F.continuous.tendsto q)
    (.of_forall hm) (hm q) ho.measurableSet.nullMeasurableSet hv
  have hz : Tendsto (fun p => vol (shift U p ∆ shift U q)) (𝓝 q) (𝓝 0) := by
    simp only [vol, shift_preimage]
    have hh := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hs
    rw [ENNReal.toReal_zero] at hh
    exact hh
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun p => ?_) hz
  rw [Real.norm_eq_abs, abs_le]
  have a := vol_triangle (shift_finite hv p) hv (shift U q)
  have b := vol_triangle (shift_finite hv q) hv (shift U p)
  rw [symmDiff_comm (shift U q) (shift U p)] at b
  unfold change
  constructor <;> linarith

theorem transverse_bound (hv : volume U ≠ ⊤) (e : E d) (h : ℝ) :
    BddAbove {s | ∃ q : E d, ⟪q,e⟫_ℝ = 0 ∧ ‖q‖ ≤ h ∧ s = change U q} := by
  refine ⟨vol U + vol U, ?_⟩
  rintro _ ⟨q,_,_,rfl⟩
  exact translation_bound hv _

theorem transverse_mono_transfer (hu : volume U ≠ ⊤) (hv : volume V ≠ ⊤)
    (e : E d) {h t : ℝ} (hh : 0 ≤ h) (ht : h ≤ t) :
    transverse U e h ≤ transverse V e t + 2 * vol (U ∆ V) := by
  refine csSup_le ⟨_,0,by simp,by simpa using hh,rfl⟩ ?_
  rintro _ ⟨q,hq,hn,rfl⟩
  exact (change_transfer hu hv q).trans (add_le_add_left
    (le_csSup (transverse_bound hv e t) ⟨q,hq,hn.trans ht,rfl⟩) _)

def truncate (U : Set (E d)) (n : ℕ) := U ∩ Metric.ball 0 (n : ℝ)

theorem truncate_finite (hv : volume U ≠ ⊤) (n : ℕ) : volume (truncate U n) ≠ ⊤ :=
  measure_ne_top_of_subset inter_subset_left hv

theorem truncate_open (ho : IsOpen U) (n : ℕ) : IsOpen (truncate U n) :=
  ho.inter Metric.isOpen_ball

theorem truncate_vol (hv : volume U ≠ ⊤) :
    Tendsto (fun n => vol (truncate U n)) atTop (𝓝 (vol U)) := by
  have hm : Monotone (truncate U) := by
    intro i j hij
    exact Set.inter_subset_inter_right _ (Metric.ball_subset_ball (Nat.cast_le.mpr hij))
  have he : (⋃ n, truncate U n) = U := by
    ext x
    refine ⟨fun h => (mem_iUnion.mp h).elim fun _ hx => hx.1, fun h => ?_⟩
    obtain ⟨n,hn⟩ := exists_nat_gt (dist x 0)
    exact mem_iUnion.mpr ⟨n,h,hn⟩
  have h := tendsto_measure_iUnion_atTop (μ := volume) hm
  rw [he] at h
  exact (ENNReal.tendsto_toReal hv).comp h

theorem truncate_tail (ho : IsOpen U) (hv : volume U ≠ ⊤) :
    Tendsto (fun n => vol (U ∆ truncate U n)) atTop (𝓝 0) := by
  have he (n : ℕ) : vol (U ∆ truncate U n) = vol U - vol (truncate U n) := by
    have hs : truncate U n ⊆ U := inter_subset_left
    rw [symmDiff_def,sdiff_eq_empty.mpr hs,union_empty]
    exact measureReal_sdiff hs (truncate_open ho n).measurableSet hv
  simp_rw [he]
  simpa using (tendsto_const_nhds (x := vol U)).sub (truncate_vol hv)

end DrumProof
