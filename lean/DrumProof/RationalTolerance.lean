-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.RationalScale
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real

variable {τ : ℝ}

def levels (τ : ℝ) : ℕ := ⌈72*(1+|log τ|)⌉₊

theorem levels_upper (τ : ℝ) : (levels τ:ℝ)+1 ≤ 74*(1+|log τ|) := by
  have h := Nat.ceil_lt_add_one (show 0 ≤ 72*(1+|log τ|) by positivity)
  unfold levels
  linarith [abs_nonneg (log τ)]

theorem log_error (n : ℕ) : log (4071*(2/3:ℝ)^n) ≤ 12 - (n:ℝ)/3 := by
  have hh : log (4071:ℝ) ≤ log (2^12:ℝ) := Real.log_le_log (by norm_num) (by norm_num)
  rw [log_pow] at hh
  norm_num only [Nat.cast_ofNat] at hh
  rw [log_mul (by norm_num) (by positivity),log_pow]
  have hs := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2/3)
  linarith only [hh,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),
    mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) n)]

theorem levels_accuracy (ht : 0 < τ) :
    4071*(2/3:ℝ)^(levels τ) ≤ (τ/4)^4 := by
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_pow (τ/4),log_div ht.ne' (by norm_num)]
  have hh : 72*(1+|log τ|) ≤ (levels τ:ℝ) := Nat.le_ceil _
  norm_num only [Nat.cast_ofNat]
  linarith only [hh,log_error (levels τ),log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4),
    neg_le_abs (log τ),abs_nonneg (log τ)]

theorem levels_count (τ : ℝ) :
    (244:ℝ)*((levels τ:ℝ)+1)^2 + 1 ≤ 1400000*rankCost 2 τ := by
  have hh := pow_le_pow_left₀ (by positivity) (levels_upper τ) 2
  unfold rankCost
  nlinarith only [hh,abs_nonneg (log τ),sq_nonneg |log τ|]

theorem levels_gap (ht : 0 < τ) :
    simpleGap (levels τ) ≤ (τ/4)^8 / 3 := by
  apply (gap_power _).trans
  rw [show (8:ℕ) = 4*2 by decide,pow_mul (τ/4)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact pow_le_pow_left₀ (by positivity)
    ((le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 4071)).trans
      (levels_accuracy ht)) 2

theorem levels_data (ht : 0 < τ) (ht' : τ ≤ 1/2) :
    Nonempty (RationalData 1400000 τ (simpleGap (levels τ)) (simpleCost (levels τ))) := by
  obtain ⟨k,b,c,z,hk,he,hs,hg,ha,hc⟩ := rational_scale (levels τ)
  have hu := levels_gap ht
  have hp : 0 < τ/4 := by positivity
  have hl : τ/4 ≤ 1 := by linarith
  refine ⟨⟨k,b,c,z,?_,fun r hr => (he r hr).trans (levels_accuracy ht),hs,hg,
    fun i => hu.trans (ha _ hp hl i),?_,hc⟩⟩
  · apply le_trans _ (levels_count τ)
    have hh : (k:ℝ) ≤ 244*((levels τ:ℝ)+1)^2 := by exact_mod_cast hk
    linarith only [hh]
  exact hu.trans ((div_le_self (by positivity) (by norm_num : (1:ℝ) ≤ 3)).trans
    (pow_le_pow_of_le_one hp.le hl (by decide : 4 ≤ 8)))

/-- A sufficient condition using a whole-exterior one-pole response,
at the explicit gap and accuracy scales shown here. -/
theorem exterior_of_response {m : ℕ} {K : Set (E m)} (hK : MeasurableSet K)
    {p B : ℝ} (hp : 0 ≤ p) (hb : 0 ≤ B)
    (h : ∀ τ : ℝ, 0 < τ → τ ≤ 1/2 →
      PoleEstimate hK hK p B τ (simpleGap (levels τ)) (simpleCost (levels τ))) :
    ExteriorApprox hK (1400000*B) p := by
  refine uniform_exterior hK hp hb ?_
  intro τ ht ht'
  exact ⟨_,_,gap_pos _,cost_pos _,levels_data ht ht',h τ ht ht'⟩

end DrumProof.Grid.Frequency
