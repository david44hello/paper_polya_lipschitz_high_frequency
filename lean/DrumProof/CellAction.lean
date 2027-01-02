-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.AffinePath
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Mask
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

/-- Average the local potential before comparing paths. The two low
terms need only satisfy a comparison after averaging the original one. -/
theorem cell_action {l s c d k : ℝ} {a b u v : ℝ → ℝ}
    (hl : l < s) (hk : 0 ≤ k)
    (ha : IntegrableOn a (Ioc l s)) (hb : IntegrableOn b (Ioc l s))
    (hu : IntegrableOn u (Ioc l s)) (hv : IntegrableOn v (Ioc l s))
    (h₁ : ∀ t ∈ Ioc l s, a t ≤ b t + c)
    (h₂ : ∀ t ∈ Ioc l s, (∫ x in Ioc l s, v x) ≤ (s-l)*(u t+d)) :
    (∫ t in Ioc l s, a t - k*u t) ≤
      (∫ t in Ioc l s, b t - k*v t) + (s-l)*(c + k*d) := by
  have hc : IntegrableOn (fun _ => c) (Ioc l s) volume := integrableOn_const (by simp)
  have hd : IntegrableOn (fun _ => d) (Ioc l s) volume := integrableOn_const (by simp)
  have hp := sub_pos.mpr hl
  have h₃ := setIntegral_mono_on ha (hb.add hc) measurableSet_Ioc h₁
  have h₄ := setIntegral_mono_on (integrableOn_const (by simp : volume (Ioc l s) ≠ ⊤)
    (C := (∫ x in Ioc l s, v x)/(s-l))) (hu.add hd) measurableSet_Ioc
    (fun t ht => (div_le_iff₀' hp).mpr (h₂ t ht))
  simp only [Pi.add_apply] at h₃ h₄
  rw [integral_add hb hc,setIntegral_const,Real.volume_real_Ioc_of_le hl.le,smul_eq_mul] at h₃
  rw [integral_add hu hd,setIntegral_const,setIntegral_const,
    Real.volume_real_Ioc_of_le hl.le,smul_eq_mul,smul_eq_mul,mul_div_cancel₀ _ hp.ne'] at h₄
  rw [integral_sub ha (hu.const_mul _),integral_sub hb (hv.const_mul _),
    integral_const_mul,integral_const_mul]
  linarith only [h₃,mul_le_mul_of_nonneg_left h₄ hk]

end DrumProof.Grid.Mask
