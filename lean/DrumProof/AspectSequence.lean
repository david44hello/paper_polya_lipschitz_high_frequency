-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.CollapseInputs

@[expose] public noncomputable section
namespace DrumProof.LongSlab
open Filter Metric

set_option autoImplicit false

/-- Divergence of either aspect ratio forces the diameter ratio to diverge.
Outside dimension three the scaled second longest semiaxis also diverges. -/
theorem shape_limits {d : ℕ} (hd : 3 ≤ d) (hj : JohnSizes d)
    {U : ℕ → Set (E d)} {x : ℕ → E d} {T : ℕ → E d ≃ₗ[ℝ] E d} {k Y : ℕ → ℝ}
    (hu : ∀ i, Body (U i)) (ht : ∀ i, MaxEllipsoid (U i) (x i) (T i))
    (hk : ∀ i, 0 < k i) {a : ℝ} (ha : 0 < a) (hl : ∀ i, a ≤ k i * inradius (U i))
    (hy : ∀ i, (d = 3 ∧ Y i = diam (U i) / inradius (U i)) ∨
      Y i = (T i).toLinearMap.singularValues 1 / (T i).toLinearMap.singularValues (d-1))
    (hh : Tendsto Y atTop atTop) :
    Tendsto (fun i => diam (U i) / inradius (U i)) atTop atTop ∧
    (d ≠ 3 → Tendsto (fun i => k i * (T i).toLinearMap.singularValues 1) atTop atTop) := by
  obtain ⟨C,hC,hsize⟩ := hj
  have hs (i : ℕ) := hsize _ (hu i) _ _ (ht i)
  have hr (i : ℕ) := (hu i).inradius_pos (show 1 ≤ d from le_trans (by decide : 1 ≤ 3) hd)
  have haxis (i : ℕ) (hi : 0 ≤ Y i)
      (he : Y i = (T i).toLinearMap.singularValues 1 / (T i).toLinearMap.singularValues (d-1)) :
      Y i * inradius (U i) ≤ C * (T i).toLinearMap.singularValues 1 := by
    have hp := pos_of_mul_pos_right ((hr i).trans_le (hs i).1) hC.le
    calc
      _ ≤ Y i * (C * (T i).toLinearMap.singularValues (d-1)) :=
        mul_le_mul_of_nonneg_left (hs i).1 hi
      _ = _ := by rw [mul_left_comm,he,div_mul_cancel₀ _ hp.ne']
  have hY := hh.eventually (eventually_ge_atTop (0 : ℝ))
  constructor
  · have hM : 0 < max 1 (C*C) := zero_lt_one.trans_le (le_max_left _ _)
    refine tendsto_atTop_mono' _ ?_ (hh.atTop_div_const hM)
    filter_upwards [hY] with i hi
    apply (div_le_div_iff₀ hM (hr i)).2
    rcases hy i with ⟨_,he⟩ | he
    · rw [he,div_mul_cancel₀ _ (hr i).ne']
      exact le_mul_of_one_le_right diam_nonneg (le_max_left _ _)
    · calc
        _ ≤ C * (T i).toLinearMap.singularValues 1 := haxis i hi he
        _ ≤ C * (C * diam (U i)) := mul_le_mul_of_nonneg_left (hs i).2 hC.le
        _ = diam (U i) * (C*C) := by rw [← mul_assoc,mul_comm]
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) diam_nonneg
  · intro hd3
    refine tendsto_atTop_mono' _ ?_ ((hh.atTop_mul_const ha).atTop_div_const hC)
    filter_upwards [hY] with i hi
    have he := (hy i).resolve_left fun h => hd3 h.1
    apply (div_le_iff₀ hC).2
    calc
      _ ≤ Y i * (k i * inradius (U i)) := mul_le_mul_of_nonneg_left (hl i) hi
      _ = k i * (Y i * inradius (U i)) := mul_left_comm _ _ _
      _ ≤ k i * (C * (T i).toLinearMap.singularValues 1) :=
        mul_le_mul_of_nonneg_left (haxis i hi he) (hk i).le
      _ = _ := by rw [mul_comm C,mul_assoc]

end DrumProof.LongSlab
