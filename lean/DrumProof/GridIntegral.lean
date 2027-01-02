-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.CellError
public import DrumProof.Subdivision
public import Mathlib.MeasureTheory.Measure.ContinuousPreimage
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof
open MeasureTheory Set Filter
open scoped symmDiff ENNReal InnerProductSpace Topology

namespace Grid

variable {d : ℕ} {U : Set (E d)} {e : E d} {H α : ℝ} {f : Frame e}

def errorSet (U : Set (E d)) {e : E d} (f : Frame e) (H α : ℝ) : Set (ProductSpace d) :=
  (f.point ⁻¹' U) ∆ marked U f H α

theorem error_measurable (hU : IsOpen U) (hH : 0 < H) (ha : 0 < α) (f : Frame e) :
    MeasurableSet (errorSet U f H α) :=
  (hU.preimage f.continuous_point).measurableSet.symmDiff (marked_open hU f hH ha).measurableSet

theorem error_lower (hU : IsOpen U) (hH : 0 < H) (ha : 0 < α) (ha' : α ≤ 1/2) (f : Frame e) :
    ENNReal.ofReal (α*H^(d-1)) * volume (errorSet U f H α) ≤ volume (disagreements U f H) := by
  rw [Measure.volume_eq_prod (ProductSpace d) (E (d-1)),
    Measure.prod_apply (disagreements_measurable hU f H),
    ← lintegral_indicator_const (error_measurable hU hH ha f)]
  apply lintegral_mono_ae
  have hall : ∀ᵐ z : ProductSpace d, ∃ j : Index d, z.2 ∈ cube H j :=
    Measure.quasiMeasurePreserving_snd.ae (cube_ae d hH)
  filter_upwards [hall] with z hz
  obtain ⟨j,hj⟩ := hz
  by_cases h : z ∈ errorSet U f H α
  · rw [indicator_of_mem h]
    exact disagree_lower hU hH ha ha' hj h
  · rw [indicator_of_notMem h]; exact zero_le

def steps (d : ℕ) (H : ℝ) := ⌈(d-1 : ℕ) * H⌉₊ + 1

theorem change_transverse (hU : Drum U) (f : Frame e)
    {q : E (d-1)} (hq : q ∈ shifts (d-1) H) :
    change U (f.trans q) ≤ steps d H * transverse U e 1 := by
  let n := steps d H
  have hn : (0:ℝ) < n := by unfold n steps; positivity
  have hbound : ‖q‖ ≤ (n:ℝ) := by
    apply (shifts_norm hq).trans
    have h := Nat.le_ceil (((d-1:ℕ):ℝ) * H)
    unfold n steps
    push_cast
    linarith
  let v := (n : ℝ)⁻¹ • f.trans q
  have hv : ‖v‖ ≤ 1 := by
    unfold v
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),f.trans.norm_map,
      inv_mul_le_iff₀ hn,mul_one]
    exact hbound
  have hm : change U v ≤ transverse U e 1 :=
    le_csSup (transverse_bound hU.2.2 _ _) ⟨v,by simp [v,real_inner_smul_left,f.orthogonal],hv,rfl⟩
  have hstep := change_nsmul hU v n
  have hx : n • v = f.trans q := by
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    exact smul_inv_smul₀ hn.ne' _
  rw [hx] at hstep
  exact hstep.trans (mul_le_mul_of_nonneg_left hm hn.le)

theorem disagreement_slice (hU : Drum U) (he : ‖e‖ = 1) (f : Frame e)
    {q : E (d-1)} (hq : q ∈ shifts (d-1) H) :
    volume {z | (z,q) ∈ disagreements U f H} ≤
      ENNReal.ofReal (steps d H * transverse U e 1) := by
  have ht : MeasurableSet (shift U (f.trans q)) := by
    rw [shift_preimage]
    exact hU.1.measurableSet.preimage (measurable_id.add measurable_const)
  have hf : volume (U ∆ shift U (f.trans q)) ≠ ⊤ :=
    measure_ne_top_of_subset symmDiff_subset_union
      (measure_union_ne_top hU.2.2 (shift_finite hU.2.2 _))
  have hx : {z | (z,q) ∈ disagreements U f H} =
      f.point ⁻¹' (U ∆ shift U (f.trans q)) := by
    ext ⟨t,y⟩
    simp only [disagreements,mem_ofPred_eq,hq,true_and,mem_symmDiff,mem_preimage,
      f.translate_normal]
  rw [hx,(f.measure_preserving he).measure_preimage
    (hU.1.measurableSet.symmDiff ht).nullMeasurableSet]
  refine le_trans (ENNReal.ofReal_toReal hf).symm.le ?_
  exact ENNReal.ofReal_le_ofReal (change_transverse hU f hq)

theorem error_upper (hU : Drum U) (he : ‖e‖ = 1) (H : ℝ) (f : Frame e) :
    volume (disagreements U f H) ≤
      ENNReal.ofReal (steps d H * transverse U e 1) * volume (shifts (d-1) H) := by
  rw [Measure.volume_eq_prod (ProductSpace d) (E (d-1)),
    Measure.prod_apply_symm (disagreements_measurable hU.1 f H),
    ← lintegral_indicator_const (shifts_open _ _).measurableSet]
  refine lintegral_mono fun q => ?_
  by_cases hq : q ∈ shifts (d-1) H
  · rw [indicator_of_mem hq]
    exact disagreement_slice hU he f hq
  · simp [disagreements,hq]

def errorConst (d : ℕ) (H α : ℝ) :=
  ((steps d H : ℝ) * vol (shifts (d-1) H)) / (α*H^(d-1))

theorem transverse_nn (hv : volume U ≠ ⊤) (e : E d) :
    0 ≤ transverse U e 1 := by
  have h : change U 0 ≤ transverse U e 1 :=
    le_csSup (transverse_bound hv e 1) ⟨0,by simp,by simp,rfl⟩
  exact le_trans (vol_nonneg _) h

theorem error_bound (hU : Drum U) (he : ‖e‖ = 1) (f : Frame e) (hH : 0 < H)
    (ha : 0 < α) (ha' : α ≤ 1/2) :
    volume (errorSet U f H α) ≤ ENNReal.ofReal (errorConst d H α * transverse U e 1) := by
  have h := (error_lower hU.1 hH ha ha' f).trans (error_upper hU he H f)
  have hp : 0 < α*H^(d-1) := by positivity
  have ht := transverse_nn hU.2.2 e
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).mp
  refine h.trans_eq ?_
  rw [← ENNReal.ofReal_mul hp.le]
  have hx : α*H^(d-1) * (errorConst d H α * transverse U e 1) =
      (steps d H * transverse U e 1) * vol (shifts (d-1) H) := by
    unfold errorConst
    field_simp
  rw [hx, ENNReal.ofReal_mul (by positivity : 0 ≤ steps d H * transverse U e 1),
    vol,ENNReal.ofReal_toReal (shifts_finite _ _)]

end Grid
end DrumProof
