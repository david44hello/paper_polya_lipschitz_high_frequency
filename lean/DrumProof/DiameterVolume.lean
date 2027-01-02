-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.CollapseInputs

@[expose] public noncomputable section
namespace DrumProof.LongSlab
open Set MeasureTheory Filter Metric

set_option autoImplicit false

/-- A long chord and a transverse ball of half the inradius give a
lower bound for volume in terms of the diameter and inradius. -/
theorem diameter_volume {d : ℕ} (hd : 2 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∀ U : Set (E d), Body U →
      c * Metric.diam U * inradius U^(d-1) ≤ vol U := by
  have hm : 1 ≤ d-1 := Nat.le_sub_one_of_lt hd
  refine ⟨vol (ball (0 : E (d-1)) 1) / 2^(d-1) / 2^(d+1),
    div_pos (div_pos (unitBall_drum (d-1)).vol_pos (pow_pos two_pos _)) (pow_pos two_pos _),?_⟩
  intro U hU
  obtain ⟨e,he,f,hchord⟩ := long_chord hd hU
  have hs := shadow_body hU he f
  obtain ⟨z,hz⟩ := half_inball hm hs
  have hb : ball z (inradius U/2) ⊆ shadow U f :=
    (ball_subset_ball (div_le_div_of_nonneg_right (inradius_shadow hd hU he f) two_pos.le)).trans hz
  have hr := hU.inradius_pos (le_trans (by decide : 1 ≤ 2) hd)
  have hv : vol (ball (0 : E (d-1)) 1) / 2^(d-1) * inradius U^(d-1) ≤
      vol (shadow U f) := calc
    _ = vol (ball (0 : E (d-1)) (inradius U/2)) := by
      rw [Slice.ball_volume hm (half_pos hr).le,div_pow,div_mul_eq_mul_div,mul_div_assoc]
    _ = vol (ball z (inradius U/2)) :=
      (Measure.addHaar_real_ball_center volume z _).symm
    _ ≤ _ := measureReal_mono hb hs.drum.2.2
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀' (pow_pos two_pos _),
    mul_comm _ (diam U),mul_assoc]
  exact (mul_le_mul_of_nonneg_left hv diam_nonneg).trans hchord

/-- A positive lower bound on the scaled inradius forces scaled volume
to diverge when the diameter-to-inradius ratio diverges. -/
theorem diameter_tendsto {d : ℕ} (hd : 2 ≤ d) {U : ℕ → Set (E d)} (hu : ∀ i, Body (U i))
    {k : ℕ → ℝ} (hk : ∀ i, 0 < k i) {a : ℝ} (ha : 0 < a)
    (hl : ∀ i, a ≤ k i * inradius (U i))
    (hdiam : Tendsto (fun i => Metric.diam (U i) / inradius (U i)) atTop atTop) :
    Tendsto (fun i => vol (U i) * k i^d) atTop atTop := by
  obtain ⟨c,hc,hvol⟩ := diameter_volume hd
  refine tendsto_atTop_mono (fun i => ?_)
    ((hdiam.const_mul_atTop hc).atTop_mul_const (pow_pos ha d))
  have hd' : 1 ≤ d := le_trans (by decide : 1 ≤ 2) hd
  have hr := (hu i).inradius_pos hd'
  calc
    _ ≤ c * (diam (U i) / inradius (U i)) * (k i * inradius (U i))^d :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le (hl i) d)
        (mul_nonneg hc.le (div_nonneg diam_nonneg hr.le))
    _ = c * diam (U i) * inradius (U i)^(d-1) * k i^d := by
      rw [mul_pow,mul_comm (k i^d),← mul_assoc,← mul_pow_sub_one (Nat.ne_of_gt hd') (inradius (U i)),
        ← mul_assoc,← mul_div_assoc,div_mul_cancel₀ _ hr.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right (hvol _ (hu i)) (pow_nonneg (hk i).le d)

end DrumProof.LongSlab
