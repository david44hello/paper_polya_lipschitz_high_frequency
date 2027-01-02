-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.FlatGeometry
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

namespace Flat

/-- Separation from both signs of the other normal controls the coefficients
of a vector in their span from its two approximate projection bounds. -/
theorem plane_inverse {m : ℕ} {v w : E m} {η H a s t : ℝ}
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hp : 0 < η) (he : η ≤ 1)
    (hd : η/2 ≤ dist v w) (hd' : η/2 ≤ dist v (-w))
    (ha : 0 < a) (ha' : a ≤ η^2/32)
    (h₁ : |⟪s • v + t • w,v⟫_ℝ| ≤ 2*H + a*‖s • v + t • w‖)
    (h₂ : |⟪s • v + t • w,w⟫_ℝ| ≤ 2*H + a*‖s • v + t • w‖) :
    max |s| |t| ≤ 32*H/η^2 := by
  have hc : |⟪v,w⟫_ℝ| ≤ 1-η^2/8 := by
    have hsub := pow_le_pow_left₀ (by positivity : 0 ≤ η/2) hd 2
    have hadd := pow_le_pow_left₀ (by positivity : 0 ≤ η/2) hd' 2
    rw [dist_eq_norm,norm_sub_sq_real,hv,hw] at hsub
    rw [dist_eq_norm,sub_neg_eq_add,norm_add_sq_real,hv,hw] at hadd
    exact abs_le.mpr ⟨by linarith only [hadd],by linarith only [hsub]⟩
  have hn : ‖s • v + t • w‖ ≤ |s| + |t| := by
    simpa only [norm_smul,Real.norm_eq_abs,hv,hw,mul_one] using norm_add_le (s • v) (t • w)
  have bound {x y : ℝ} (hy : |y| ≤ |x|)
      (hx : |x + y*⟪v,w⟫_ℝ| ≤ 2*H + a*(|x| + |y|)) : |x| ≤ 32*H/η^2 := by
    have htri := abs_sub (x + y*⟪v,w⟫_ℝ) (y*⟪v,w⟫_ℝ)
    rw [add_sub_cancel_right,abs_mul,mul_comm |y|] at htri
    have hg : 0 ≤ 1-η^2/8 := by linarith only [pow_le_pow_left₀ hp.le he 2]
    have hcross := mul_le_mul hc hy (abs_nonneg y) hg
    apply (le_div_iff₀ (by positivity : 0 < η^2)).2
    linarith only [htri,hx,hcross,mul_le_mul_of_nonneg_left hy ha.le,
      mul_le_mul_of_nonneg_right ha' (abs_nonneg x)]
  have herr := add_le_add_right (mul_le_mul_of_nonneg_left hn ha.le) (2*H)
  rcases le_total |t| |s| with h | h
  · rw [max_eq_left h]
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,
      real_inner_self_eq_norm_sq,hv,one_pow,mul_one,real_inner_comm v w] at h₁
    exact bound h (h₁.trans herr)
  · rw [max_eq_right h]
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,
      real_inner_self_eq_norm_sq,hw,one_pow,mul_one,add_comm] at h₂
    rw [add_comm |s| |t|] at herr
    exact bound h (h₂.trans herr)

end Flat

end DrumProof.Grid.Frequency
