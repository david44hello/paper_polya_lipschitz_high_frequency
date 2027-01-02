-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.AxialPositive
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology

variable {d : ℕ} {U : Set (E d)} {e : E d} {c C B : ℝ}

/-- Extended limsup avoids assigning a real default to ratios unbounded near zero. -/
def RatioTest (U : Set (E d)) (e : E d) (B c C : ℝ) : Prop :=
  limsup (fun h : ℝ => ENNReal.ofReal (transverse U e h / axial U e (B*h))) (𝓝[>] 0) <
    ENNReal.ofReal (c/C)

theorem RatioTest.bound (hU : Drum U) (he : ‖e‖ = 1) (hB : 0 < B)
    (hC : 0 < C) (h : RatioTest U e B c C) :
    ∃ r : ℝ, 0 < r ∧ ∀ t ∈ Ioo 0 r, C * transverse U e t < c * axial U e (B*t) := by
  obtain ⟨r,hr,ht⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (eventually_lt_of_limsup_lt h)
  refine ⟨r,hr,?_⟩
  intro t htr
  have hV := axial_pos hU he (mul_pos hB htr.1)
  have hr' : transverse U e t / axial U e (B*t) < c / C :=
    lt_of_not_ge fun hge => (ht htr).not_ge (ENNReal.ofReal_le_ofReal hge)
  rw [div_lt_div_iff₀ hV hC,mul_comm (transverse U e t)] at hr'
  exact hr'

/-- Uniform low-frequency exclusion on sets of shrinking volume. -/
theorem contraction_low (hd : 1 ≤ d) (hU : Drum U) (he : ‖e‖ = 1) (K : ℝ) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L : ℝ, 0 < L → L ≤ L₀ →
    ∀ k : ℝ, 0 < k → k ≤ K → count (stretch U e L) (k^2) = 0 := by
  obtain ⟨δ,hδ,h⟩ := small_volume_gap hd K
  have hv := hU.vol_pos
  refine ⟨(δ/2)/vol U,by positivity,?_⟩
  intro L hL hL₀
  apply h _ (stretched_drum hU he hL)
  rw [stretched_volume U he hL]
  exact lt_of_le_of_lt ((le_div_iff₀ hv).mp hL₀) (half_lt_self hδ)

theorem contraction_high (hU : Drum U) (he : ‖e‖ = 1)
    (hc : 0 < c) (hC : 0 < C) (hdir : DirectionalAt d c C)
    (hB : 0 < B) (ht : RatioTest U e B c C) :
    ∃ K : ℝ, 0 < K ∧ ∀ L : ℝ, 0 < L → L ≤ 1/B →
      ∀ k : ℝ, K < k → 0 < deficit (stretch U e L) k := by
  obtain ⟨r,hr,h⟩ := ht.bound hU he hB hC
  refine ⟨1/r,by positivity,?_⟩
  intro L hL hLB k hk
  have hkp : 0 < k := lt_trans (by positivity) hk
  have hp : 0 < 1/k := by positivity
  have hkr : 1/k < r := by
    rw [div_lt_iff₀ hkp,mul_comm]
    exact (div_lt_iff₀ hr).mp hk
  have hrad : B * (1/k) ≤ 1/k/L := by
    rw [le_div_iff₀ hL, mul_right_comm]
    exact mul_le_of_le_one_left hp.le ((le_div_iff₀' hB).mp hLB)
  have hm := axial_mono hU.2.2 e (mul_pos hB hp).le hrad
  have hs := (h _ ⟨hp,hkr⟩).trans_le (mul_le_mul_of_nonneg_left hm hc.le)
  have hF := stretched_drum hU he hL
  apply lt_of_lt_of_le _ (hdir _ hF.1 hF.2.2 e he k hkp)
  apply mul_pos (pow_pos hkp _)
  obtain ⟨ha,hw⟩ := stretched_moduli hU he hL hp
  rw [ha,hw,mul_left_comm c,mul_left_comm C,← mul_sub]
  exact mul_pos hL (sub_pos.mpr hs)

/-- Corollary B9.3 with the same positive constants as in the directional bound. -/
theorem corollary_B9_3 (hd : 2 ≤ d) (hU : Drum U) (he : ‖e‖ = 1)
    (hc : 0 < c) (hC : 0 < C) (hdir : DirectionalAt d c C)
    (hB : 0 < B) (ht : RatioTest U e B c C) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L : ℝ, 0 < L → L ≤ L₀ → StrictPolya (stretch U e L) := by
  obtain ⟨K,_,hh⟩ := contraction_high hU he hc hC hdir hB ht
  obtain ⟨L₀,hL₀,hl⟩ := contraction_low (by omega) hU he K
  refine ⟨min L₀ (1/B),by positivity,?_⟩
  intro L hL hLL k hk
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hLL
  rcases le_or_gt k K with h|h
  · rw [deficit,hl L hL h₁ k hk h,Nat.cast_zero,sub_zero]
    exact mul_pos (mul_pos (weyl_pos d) (stretched_drum hU he hL).vol_pos) (pow_pos hk _)
  · exact hh L hL h₂ k h

end DrumProof
