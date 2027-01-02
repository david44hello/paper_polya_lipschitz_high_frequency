-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.MobiusPoles
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real

variable {B r : ℝ} {z : ℂ} {ι : Type} [Fintype ι]

theorem convert_term (hb : 1 ≤ B) (hr : 0 ≤ r) (hz : Acceptable B z) (c : ℂ) :
    c / ((parameter r:ℂ) - z) =
      -(c / (1+z)) + (-2*c/(1+z)^2) / ((r:ℂ)-invertPole z) := by
  have hd : (1:ℂ)+r ≠ 0 := by exact_mod_cast (by positivity : 1+r ≠ 0)
  have hv : 1+z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le (denom_lower hz))
  have hw : (r:ℂ)-invertPole z ≠ 0 := norm_pos_iff.mp
    ((by have := zero_lt_one.trans_le hb
         positivity : 0 < (4*B)⁻¹).trans_le (real_gap hb hz hr))
  have he : (parameter r:ℂ)-z = -((r:ℂ)-invertPole z)*(1+z)/(1+r) := by
    unfold parameter invertPole
    push_cast
    field_simp
    ring
  rw [he,neg_mul,neg_div,div_neg]
  field_simp
  unfold invertPole
  field_simp
  ring

namespace Fractions

def convert (p : Fractions ι) : Fractions ι where
  b := p.b + ∑ i, -(p.c i / (1+p.z i))
  c := fun i => -2*p.c i/(1+p.z i)^2
  z := fun i => invertPole (p.z i)

theorem converted {p : Fractions ι} (hb : 1 ≤ B) (hz : ∀ i, Acceptable B (p.z i))
    (hr : 0 ≤ r) : p.convert.val r = p.val (parameter r) := by
  have he i := convert_term hb hr (hz i) (p.c i)
  simp only [val,convert,he,Finset.sum_add_distrib,add_assoc]

theorem convert_cost {p : Fractions ι} (hz : ∀ i, Acceptable B (p.z i)) :
    p.convert.cost ≤ 3*p.cost := by
  have h₁ (i) : ‖-(p.c i / (1+p.z i))‖ ≤ ‖p.c i‖ := by
    rw [norm_neg,norm_div]
    exact div_le_self (norm_nonneg _) (denom_lower (hz i))
  have h₂ (i) : ‖-2*p.c i/(1+p.z i)^2‖ ≤ 2*‖p.c i‖ := by
    rw [norm_div,norm_pow,norm_mul,norm_neg,Complex.norm_ofNat]
    exact div_le_self (by positivity) (one_le_pow₀ (denom_lower (hz i)))
  have hu := (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun i _ => h₁ i)
  have hv := Finset.sum_le_sum (s := Finset.univ) fun i _ => h₂ i
  rw [← Finset.mul_sum] at hv
  simp only [cost,convert]
  apply (add_le_add (norm_add_le _ _) hv).trans
  linarith only [hu,norm_nonneg p.b]

end Fractions

end DrumProof.Grid.Frequency
