-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.RoughCharge
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Real

set_option autoImplicit false

namespace Rough

/-- Both rates have a common scale factor, with one extra width in the gain. -/
theorem rates {m : ℕ} {g ℓ : ℝ} (hg : 0 < g) (hl : 0 < ℓ) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ {w ε : ℝ}, 0 < w → 0 < ε →
      gainRate m ε g w * (w/(2*(m+1:ℝ))) = π * (A*w*(ε/w^m)) ∧
      lossRate m ε w * 4 * (2*(2*ℓ)) = π * (B*(ε/w^m)) := by
  have := pack_pos m
  refine ⟨g/4/(packVolume m*20^m)/(2*(m+1:ℝ))/π,
    50*(16:ℝ)^m/packVolume m*4*(2*(2*ℓ))/π,by positivity,by positivity,?_⟩
  intro w ε _ _
  constructor
  · rw [← mul_assoc π,← mul_assoc π,mul_div_cancel₀ _ pi_pos.ne',gainRate,mul_pow]
    simp only [div_eq_mul_inv,mul_inv_rev,mul_comm,mul_left_comm,mul_assoc]
  · rw [← mul_assoc π,mul_div_cancel₀ _ pi_pos.ne',lossRate,div_pow]
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,mul_comm,mul_left_comm,mul_assoc]

theorem balance {m : ℕ} {A B w ε g ℓ M V X Y η n W : ℝ}
    (ha : gainRate m ε g w * (w/(2*(m+1:ℝ))) = π * (A*w*(ε/w^m)))
    (hb : lossRate m ε w * 4 * (2*(2*ℓ)) = π * (B*(ε/w^m)))
    (hg : 0 < g) (he : 0 < ε) (hw : 0 < w)
    (hx : w/(2*(m+1:ℝ))*M ≤ X)
    (hy : Y ≤ π*η*M)
    (h : π*n ≤ π*W - gainRate m ε g w * X +
      lossRate m ε w * 4 * (2*(2*ℓ)*V) + Y) :
    A*w*(ε/w^m)*M - B*(ε/w^m)*V - η*M ≤ W-n := by
  have hx' := mul_le_mul_of_nonneg_left hx (gain_pos m he hg hw).le
  rw [← mul_assoc,ha] at hx'
  rw [← mul_assoc _ (2*(2*ℓ)) V,hb] at h
  apply le_of_mul_le_mul_left _ pi_pos
  linarith only [h,hx',hy]

end Rough

end DrumProof.Grid.Frequency
