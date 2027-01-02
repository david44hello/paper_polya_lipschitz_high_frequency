-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.SlabShape
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.LongSlab
open Set MeasureTheory Metric Grid
open scoped ENNReal

variable {d : ℕ} {U : Set (E d)} {a b e : E d}

/-- Adding the chord to a point of the body gives points in its double,
since their halves are midpoints in the body. -/
private theorem chord_fiber (hU : Body U) (ha : a ∈ U) (hb : b ∈ U)
    (hp : 0 < dist b a) (hdir : dist b a • e = b - a) (f : Frame e)
    {y : E (d-1)} (hy : y ∈ shadow U f) :
    ENNReal.ofReal (dist b a) ≤ volume {t : ℝ | f.point (t,y) + a ∈ dilateSet 2 U} := by
  obtain ⟨x,hx⟩ := mem_iUnion.mp hy
  change f.point (x,y) ∈ U at hx
  have hlen : volume (Icc x (x + dist b a)) = ENNReal.ofReal (dist b a) := by
    rw [Real.volume_Icc,add_sub_cancel_left]
  rw [← hlen]
  apply measure_mono
  rintro t ⟨ht,ht'⟩
  have hs : (t-x) / dist b a ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr ht) hp.le, (div_le_one hp).mpr (by linarith)⟩
  have hc := hU.2.2.2.add_smul_sub_mem ha hb hs
  rw [← hdir,smul_smul,div_mul_cancel₀ _ hp.ne'] at hc
  have heq : f.point (t,y) + a = f.point (x,y) + (a + (t-x) • e) := by
    simp only [Frame.point,sub_smul]
    abel
  change (2:ℝ)⁻¹ • (f.point (t,y) + a) ∈ U
  rw [heq]
  simpa only [midpoint_eq_smul_add,invOf_eq_inv] using hU.2.2.2.midpoint_mem hx hc

private theorem chord_shadow_le (hU : Body U) (ha : a ∈ U) (hb : b ∈ U)
    (hp : 0 < dist b a) (hdir : dist b a • e = b - a) (he : ‖e‖ = 1) (f : Frame e) :
    dist b a * vol (shadow U f) ≤ 2^d * vol U := by
  have hV := hU.drum.dilate (by norm_num : (0:ℝ) < 2)
  let A := (fun p : E d => p + a) ⁻¹' dilateSet 2 U
  have ho : IsOpen A := hV.1.preimage (continuous_id.add continuous_const)
  have hA : (volume.prod volume) (f.point ⁻¹' A) = volume (dilateSet 2 U) := by
    calc
      _ = volume A := (f.measure_preserving he).measure_preimage ho.measurableSet.nullMeasurableSet
      _ = _ := by unfold A; rw [measure_preimage_add_right]
  have hm : MeasurableSet (shadow U f) :=
    (isOpen_iUnion (Slice.open_section hU.1 f)).measurableSet
  have h : ENNReal.ofReal (dist b a) * volume (shadow U f) ≤ volume (dilateSet 2 U) := by
    rw [← hA,Measure.prod_apply_symm (ho.preimage f.continuous_point).measurableSet,
      ← lintegral_indicator_const hm]
    refine lintegral_mono fun y => ?_
    by_cases hy : y ∈ shadow U f
    · rw [indicator_of_mem hy]
      exact chord_fiber hU ha hb hp hdir f hy
    · rw [indicator_of_notMem hy]
      exact zero_le
  rw [← vol_dilateSet (by norm_num : (0:ℝ) < 2)]
  simpa only [vol,ENNReal.toReal_mul,ENNReal.toReal_ofReal hp.le] using
    ENNReal.toReal_mono hV.2.2 h

/-- A chord longer than half the diameter controls the transverse shadow. -/
theorem long_chord (hd : 2 ≤ d) {U : Set (E d)} (hU : Body U) :
    ∃ (e : E d) (_ : ‖e‖ = 1) (f : Grid.Frame e),
      Metric.diam U * vol (shadow U f) ≤ 2^(d+1) * vol U := by
  have hD : 0 < Metric.diam U := by
    let : NeZero d := ⟨by omega⟩
    obtain ⟨x,hx⟩ := hU.2.1
    obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp hU.1 x hx
    have h := Metric.diam_mono hs hU.2.2.1
    rw [Metric.diam_ball_eq x hr.le] at h
    linarith
  obtain ⟨b,hb,a,ha,hba⟩ : ∃ b ∈ U, ∃ a ∈ U, Metric.diam U / 2 < dist b a := by
    by_contra! h
    exact (half_lt_self hD).not_ge (Metric.diam_le_of_forall_dist_le_of_nonempty hU.2.1 h)
  have hp := (half_pos hD).trans hba
  let e := (dist b a)⁻¹ • (b - a)
  have he : ‖e‖ = 1 := by
    unfold e
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),
      ← dist_eq_norm,inv_mul_cancel₀ hp.ne']
  have hdir : dist b a • e = b - a := smul_inv_smul₀ hp.ne' _
  obtain ⟨f⟩ := Frame.exists_frame (by omega : 1 ≤ d) he
  refine ⟨e,he,f,?_⟩
  calc
    _ ≤ 2 * dist b a * vol (shadow U f) :=
      mul_le_mul_of_nonneg_right (by linarith) (vol_nonneg _)
    _ = 2 * (dist b a * vol (shadow U f)) := mul_assoc _ _ _
    _ ≤ 2 * (2^d * vol U) :=
      mul_le_mul_of_nonneg_left (chord_shadow_le hU ha hb hp hdir he f) (by norm_num)
    _ = _ := by rw [pow_succ]; ring

end DrumProof.LongSlab
