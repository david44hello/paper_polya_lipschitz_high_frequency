-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.RoughCore
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency.Rough
open Set MeasureTheory Metric
open scoped ENNReal symmDiff

set_option autoImplicit false

/-- At a point where the majority label differs from membership in F,
at least half the ball of translations changes membership. -/
private theorem majority_fiber {m : ℕ} {F : Set (E m)} (ho : IsOpen F)
    {s : ℝ} {x : E m} (hx : x ∈ F ∆ majority F s) :
    ENNReal.ofReal (vol (ball (0 : E m) s)/2) ≤
      volume {q ∈ ball (0 : E m) s | x ∈ F ∆ shift F q} := by
  have hp := Measure.measurePreserving_sub_left (volume : Measure (E m)) x
  have hb {q : E m} (hq : x-q ∈ ball x s) : q ∈ ball (0 : E m) s := by
    rw [mem_ball,dist_comm,dist_eq_norm,sub_sub_cancel] at hq
    simpa [mem_ball] using hq
  have ht (q : E m) : x ∈ shift F q ↔ x-q ∈ F := by
    rw [shift_preimage,mem_preimage,sub_eq_add_neg]
  rcases hx with ⟨hin,hout⟩|⟨hin,hout⟩
  · have hu : vol (ball x s ∩ F) ≤ vol (ball (0 : E m) s)/2 := le_of_not_gt hout
    have hv : vol (ball x s ∩ F) + vol (ball x s \ F) = vol (ball (0 : E m) s) :=
      (measureReal_inter_add_sdiff ho.measurableSet measure_ball_lt_top.ne).trans
        (Measure.addHaar_real_ball_center volume x s)
    have hl : vol (ball (0 : E m) s)/2 ≤ vol (ball x s \ F) := by linarith only [hu,hv]
    have he := (ENNReal.ofReal_le_ofReal hl).trans ENNReal.ofReal_toReal_le
    rw [← hp.measure_preimage (measurableSet_ball.diff ho.measurableSet).nullMeasurableSet] at he
    refine he.trans (measure_mono ?_)
    intro q hq
    change x-q ∈ ball x s \ F at hq
    exact ⟨hb hq.1,.inl ⟨hin,fun h => hq.2 ((ht q).mp h)⟩⟩
  · have hl : vol (ball (0 : E m) s)/2 < vol (ball x s ∩ F) := hin
    have he := (ENNReal.ofReal_le_ofReal hl.le).trans ENNReal.ofReal_toReal_le
    rw [← hp.measure_preimage (measurableSet_ball.inter ho.measurableSet).nullMeasurableSet] at he
    refine he.trans (measure_mono ?_)
    intro q hq
    change x-q ∈ ball x s ∩ F at hq
    exact ⟨hb hq.1,.inr ⟨(ht q).mpr hq.2,hout⟩⟩

/-- Integrating disagreements in both orders bounds the volume changed
by the ball majority rule. -/
theorem majority_cost {m : ℕ} {F : Set (E m)} (ho : IsOpen F) (hf : volume F ≠ ⊤)
    {s : ℝ} (hs : 0 < s) (hm : MeasurableSet (majority F s))
    {P : ℝ} (hp : 0 ≤ P) (h : ∀ q, change F q ≤ ‖q‖*P) :
    volume (majority F s) ≠ ⊤ ∧ vol (F ∆ majority F s) ≤ 2*s*P := by
  let B := ball (0 : E m) s
  let D := {z : E m × E m | z.2 ∈ B ∧ z.1 ∈ F ∆ shift F z.2}
  have hB : MeasurableSet B := measurableSet_ball
  have hd : MeasurableSet D := by
    simp only [D,shift_preimage]
    exact (hB.preimage measurable_snd).inter ((ho.measurableSet.preimage measurable_fst).symmDiff
      (ho.measurableSet.preimage (measurable_fst.add measurable_snd.neg)))
  have hl : ENNReal.ofReal (vol B/2) * volume (F ∆ majority F s) ≤ volume D := by
    rw [Measure.volume_eq_prod (E m) (E m),Measure.prod_apply hd,
      ← lintegral_indicator_const (ho.measurableSet.symmDiff hm)]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ F ∆ majority F s
    · rw [indicator_of_mem hx]
      exact majority_fiber ho hx
    · rw [indicator_of_notMem hx]
      exact zero_le
  have hu : volume D ≤ ENNReal.ofReal (s*P) * volume B := by
    rw [Measure.volume_eq_prod (E m) (E m),Measure.prod_apply_symm hd,
      ← lintegral_indicator_const hB]
    refine lintegral_mono fun q => ?_
    by_cases hq : q ∈ B
    · rw [indicator_of_mem hq]
      have hn : ‖q‖ < s := by simpa [B,mem_ball] using hq
      refine (measure_mono (show (fun x => (x,q)) ⁻¹' D ⊆ F ∆ shift F q from
        fun _ hx => hx.2)).trans ?_
      refine (ENNReal.ofReal_toReal (measure_symmDiff_ne_top hf (shift_finite hf q))).symm.le.trans ?_
      exact ENNReal.ofReal_le_ofReal ((h q).trans (mul_le_mul_of_nonneg_right hn.le hp))
    · simp [D,hq]
  have hb : 0 < vol B :=
    ENNReal.toReal_pos (measure_ball_pos (μ := volume) _ hs).ne' measure_ball_lt_top.ne
  have he : volume (F ∆ majority F s) ≤ ENNReal.ofReal (2*s*P) := by
    apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (half_pos hb)).ne'
      ENNReal.ofReal_ne_top).mp
    refine (hl.trans hu).trans_eq ?_
    rw [← ENNReal.ofReal_mul (half_pos hb).le,
      show vol B/2 * (2*s*P) = s*P * vol B by ring,
      ENNReal.ofReal_mul (mul_nonneg hs.le hp),vol,ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  have hsub : majority F s ⊆ F ∪ (F ∆ majority F s) := by
    rw [symmDiff_def]
    tauto_set
  refine ⟨measure_ne_top_of_subset hsub (measure_union_ne_top hf
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top he)),?_⟩
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

end DrumProof.Grid.Frequency.Rough
