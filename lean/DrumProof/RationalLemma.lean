-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.RationalTolerance
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real

variable {t M : ℝ}

theorem simpleCost_log (n : ℕ) : log (simpleCost n) ≤ 26*(n:ℝ)+17 := by
  rw [simpleCost,log_pow]
  have he := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2))
    (Nat.cast_nonneg (α := ℝ) (26*n+17))
  push_cast at he ⊢
  linarith only [he]

theorem simpleGap_cost (n : ℕ) : (simpleGap n)⁻¹ ≤ simpleCost n := by
  rw [simpleGap,inv_inv,simpleCost,show (4:ℝ) = 2^2 by norm_num,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem cheap_coefficients {k : ℕ} {b : ℂ} {c : Fin k → ℂ} {n : ℕ}
    (h : ‖b‖ + 2*((∑ i, ‖c i‖)/simpleGap n) ≤ simpleCost n) :
    ‖b‖ + ∑ i, ‖c i‖ ≤ simpleCost n := by
  have he := le_div_iff₀ (gap_pos n) |>.mpr (mul_le_of_le_one_right
    (show 0 ≤ ∑ i, ‖c i‖ by positivity) (gap_small n))
  linarith only [he,h,show 0 ≤ ∑ i, ‖c i‖ by positivity]

/-- Uniform rational approximation of the spectral weight. The distance
estimate is stated for every point of the nonnegative real axis. -/
theorem rational_lemma (hm : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, exp 1 ≤ t →
      ∃ (k : ℕ) (b : ℂ) (c z : Fin k → ℂ),
        (k:ℝ) ≤ C*(log t)^2 ∧
        (∀ r : ℝ, 0 ≤ r → ‖rational b c z r - ↑(f r)‖ ≤ t ^ (-M)) ∧
        (∀ i, ‖z i‖ ≤ 2) ∧ (∀ i, ∀ r : ℝ, 0 ≤ r → t ^ (-C) ≤ ‖(r:ℂ)-z i‖) ∧
        ‖b‖ + ∑ i, ‖c i‖ ≤ t ^ C := by
  let D := 38+3*M
  let C := 244*D^2+26*D+17
  have hd : 0 < D := by unfold D; positivity
  refine ⟨C,by unfold C; positivity,?_⟩
  intro t ht
  have hp := (exp_pos 1).trans_le ht
  have hl : 1 ≤ log t := by rw [← Real.exp_le_exp,exp_log hp]; exact ht
  have hq := zero_lt_one.trans_le hl
  let n := ⌈(36+3*M)*log t⌉₊
  have hn : (36+3*M)*log t ≤ (n:ℝ) := Nat.le_ceil _
  have hu : (n:ℝ)+1 ≤ D*log t := by
    unfold n D
    linarith only [hl,Nat.ceil_lt_add_one (show 0 ≤ (36+3*M)*log t by positivity)]
  have hv : simpleCost n ≤ t ^ C := by
    apply (Real.log_le_log_iff (cost_pos n) (by positivity)).mp
    rw [Real.log_rpow hp]
    unfold C
    linarith only [hu,hl,simpleCost_log n,show 0 ≤ D^2*log t by positivity]
  obtain ⟨k,b,c,z,hk,he,hs,hg,_,hc⟩ := rational_scale n
  refine ⟨k,b,c,z,?_,?_,hs,?_,(cheap_coefficients hc).trans hv⟩
  · have h₁ : (k:ℝ) ≤ 244*((n:ℝ)+1)^2 := by exact_mod_cast hk
    unfold C
    linarith only [h₁,pow_le_pow_left₀ (by positivity) hu 2,
      show 0 ≤ D*(log t)^2 by positivity,sq_nonneg (log t)]
  · intro r hr
    apply (he r hr).trans
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_rpow hp]
    linarith only [log_error n,hn,hl]
  intro i r hr
  apply le_trans _ (hg i r hr)
  rw [Real.rpow_neg hp.le]
  exact (inv_anti₀ (inv_pos.mpr (gap_pos n)) ((simpleGap_cost n).trans hv)).trans_eq
    (inv_inv _)

end DrumProof.Grid.Frequency
