-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.SlabTrial
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency

set_option autoImplicit false

def bufferRate (t : ℝ) := 32/((t^2/1000)*t)

/-- The coefficient of the logarithmic cost is uniform in the slab scale. -/
theorem stationary_bound (m : ℕ) [NeZero m] {C : ℝ} (hc : 0 < C) :
    ∃ A : ℝ, 0 < A ∧ ∀ {u t p q c : ℝ}, 0 < t → t ≤ 1/250 → 0 ≤ q → q ≤ p →
      stationary m t (u + C*t*Barrier.logCost (m+3) t*p) q (C*Barrier.logCost (m+3) t*p) c ≤
        u + A*t*Barrier.logCost (m+3) t*p + bufferRate t*c := by
  have htail := tailConstant_pos m
  refine ⟨11*C + 8*|bandPrice m| + 2*tailConstant m, by positivity, ?_⟩
  intro u t p q c ht ht' hq hqp
  have hp := hq.trans hqp
  have hpow : t^5 ≤ t := pow_le_of_le_one ht.le (by linarith) (by decide)
  let L := Barrier.logCost (m+3) t
  have hL : 1 ≤ L := Barrier.logCost_ge_one _ _
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hqL : q ≤ L*p := hqp.trans (le_mul_of_one_le_left hp hL)
  have hlog := Barrier.logCost_dominates (j := 1) (by decide) (m+3) t
  rw [pow_one] at hlog
  unfold stationary fixedRate tubeRate
  calc
    _ ≤ u + C*t*L*p + 2*t*(|bandPrice m| * (4*(L*p)) + 4*(C*L*p)) +
        2*(tailConstant m * (t*L*p + 0) + t*(C*L*p) + (1/(t^2/1000))*(16*c/t)) := by
      gcongr
    _ = _ := by
      unfold L bufferRate
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

end DrumProof.Grid.Frequency
