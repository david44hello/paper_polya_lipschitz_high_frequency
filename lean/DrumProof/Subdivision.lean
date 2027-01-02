-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.Translations
public import Mathlib.MeasureTheory.Measure.ContinuousPreimage
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof
open MeasureTheory Set Filter
open scoped symmDiff ENNReal InnerProductSpace Topology

variable {d : ℕ} {U : Set (E d)} {e : E d}

theorem shift_add (U : Set (E d)) (p q : E d) : shift U (p+q) = shift (shift U q) p := by
  rw [shift,shift,shift,image_image]
  congr 1
  funext x
  abel

theorem change_add (hU : Drum U) (p q : E d) :
    change U (p+q) ≤ change U p + change U q := by
  unfold change
  refine (vol_triangle (shift_finite hU.2.2 p) hU.2.2 _).trans_eq ?_
  rw [shift_add, vol_shift_diff]

theorem change_eq_overlap (hU : Drum U) (e : E d) (t : ℝ) :
    change U (t • e) = 2 * (vol U - overlap U e t) := by
  have hq : MeasurableSet (shift U (t • e)) := by
    rw [shift_preimage]
    exact hU.1.measurableSet.preimage (measurable_id.add measurable_const)
  have hv := shift_finite hU.2.2 (t • e)
  have h₁ := measureReal_sdiff_add_inter (μ := volume) hq hU.2.2
  have h₂ := measureReal_sdiff_add_inter (μ := volume) hU.1.measurableSet hv
  rw [inter_comm] at h₂
  have he : volume.real (shift U (t • e)) = volume.real U := by
    simp only [Measure.real,measure_shift]
  change volume.real (U ∆ shift U (t • e)) =
    2 * (volume.real U - volume.real (U ∩ shift U (t • e)))
  rw [measureReal_symmDiff_eq hU.1.measurableSet hq hU.2.2 hv]
  linarith

theorem change_nsmul (hU : Drum U) (q : E d) (n : ℕ) :
    change U (n • q) ≤ (n : ℝ) * change U q := by
  induction n with
  | zero => simp [change,shift,vol]
  | succ n ih =>
    rw [succ_nsmul,Nat.cast_succ,add_mul,one_mul]
    exact (change_add hU _ _).trans (add_le_add_left ih _)

theorem change_subdivision (hU : Drum U) (e : E d) {T h : ℝ} (hh : 0 < h) (hT : h ≤ T) :
    change U (T • e) * h ≤ 2 * T * axial U e h := by
  have ht := hh.trans_le hT
  let n := ⌈T/h⌉₊
  have hr : 1 ≤ T/h := (le_div_iff₀ hh).mpr (by simpa using hT)
  have hn : T/h ≤ (n:ℝ) := Nat.le_ceil _
  have hp : 0 < (n:ℝ) := (div_pos ht hh).trans_le hn
  have hb : (n:ℝ) * h ≤ 2*T := by
    have hx : (n:ℝ) < T/h + 1 := Nat.ceil_lt_add_one (by positivity)
    rw [← le_div_iff₀ hh,mul_div_assoc]
    linarith
  have hs : |T/n| ≤ h := by
    rw [abs_of_pos (by positivity),div_le_iff₀' hp]
    exact (div_le_iff₀ hh).mp hn
  have ha : change U ((T/n) • e) ≤ axial U e h :=
    le_csSup (axial_bound hU.2.2 e h) ⟨_,hs,rfl⟩
  have hstep := change_nsmul hU ((T/n) • e) n
  rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,mul_div_cancel₀ _ hp.ne'] at hstep
  have hsum := hstep.trans (mul_le_mul_of_nonneg_left ha hp.le)
  linarith only [mul_le_mul_of_nonneg_right hsum hh.le,
    mul_le_mul_of_nonneg_right hb (axial_nonneg hU.2.2 e hh.le)]

theorem overlap_subdivision (hU : Drum U) (e : E d) {T h δ : ℝ} (hh : 0 < h) (hT : h ≤ T)
    (hg : overlap U e T ≤ δ * vol U) :
    (1 - δ) * vol U * h / T ≤ axial U e h := by
  have hm := change_subdivision hU e hh hT
  rw [change_eq_overlap hU] at hm
  rw [div_le_iff₀ (hh.trans_le hT)]
  linarith only [hm,mul_le_mul_of_nonneg_right hg hh.le]

end DrumProof
