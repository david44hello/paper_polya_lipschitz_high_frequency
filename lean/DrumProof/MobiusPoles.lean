-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.RationalWeight
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real

open Complex (I)

def invertPole (z : ℂ) := (1-z)/(1+z)

variable {B a r : ℝ} {z : ℂ}

theorem denom_lower (h : Acceptable B z) : 1 ≤ ‖1+z‖ := by
  rcases h with ⟨s,_,_,rfl⟩|h
  · simpa using Complex.re_le_norm (1+(s:ℂ)*I)
  have hh := norm_sub_norm_le z (-1)
  rw [norm_neg,norm_one,sub_neg_eq_add,add_comm z] at hh
  linarith

theorem imaginary_size (s : ℝ) : ‖invertPole ((s:ℂ)*I)‖ = 1 := by
  have he : ‖1-(s:ℂ)*I‖ = ‖1+(s:ℂ)*I‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
    simp
  have hh : 1 ≤ ‖1+(s:ℂ)*I‖ := by simpa using Complex.re_le_norm (1+(s:ℂ)*I)
  rw [invertPole,norm_div,he,div_self (by linarith)]

theorem imaginary_gap (hb : 0 < B) (hz : ImaginaryPole B z) (r : ℝ) :
    B⁻¹ ≤ ‖(r:ℂ)-invertPole z‖ := by
  obtain ⟨s,hl,hu,rfl⟩ := hz
  apply le_trans _ (Complex.abs_im_le_norm _)
  have he : (invertPole ((s:ℂ)*I)).im = -(2*s)/(1+s^2) := by
    rw [invertPole,Complex.div_im,Complex.normSq_apply]
    simp
    ring
  rw [Complex.sub_im,Complex.ofReal_im,zero_sub,abs_neg,he,abs_div,abs_neg,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2),abs_of_pos (by positivity : 0 < 1+s^2),
    ← one_div,div_le_div_iff₀ hb (by positivity)]
  nlinarith only [(inv_le_iff_one_le_mul₀ hb).mp hl,
    mul_le_mul_of_nonneg_right hu (abs_nonneg s),sq_abs s]

theorem outside_close (hz : ‖z‖ = 4) : ‖invertPole z + 1‖ ≤ 2/3 := by
  have ht := norm_sub_norm_le z (-1)
  rw [norm_neg,norm_one,sub_neg_eq_add,add_comm z] at ht
  have hu : 3 ≤ ‖1+z‖ := by linarith
  have hh : 1+z ≠ 0 := norm_pos_iff.mp (by linarith)
  rw [invertPole,div_add_one hh,show (1:ℂ)-z+(1+z)=2 by ring,norm_div,Complex.norm_ofNat]
  exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hu

theorem pole_size (hz : Acceptable B z) : ‖invertPole z‖ ≤ 2 := by
  rcases hz with ⟨s,_,_,rfl⟩|h
  · rw [imaginary_size]; norm_num
  have hh := norm_sub_norm_le (invertPole z) (-1)
  rw [sub_neg_eq_add,norm_neg,norm_one] at hh
  linarith only [hh,outside_close h]

theorem real_gap (hb : 1 ≤ B) (hz : Acceptable B z) (hr : 0 ≤ r) :
    (4*B)⁻¹ ≤ ‖(r:ℂ)-invertPole z‖ := by
  rcases hz with h|h
  · have hp := zero_lt_one.trans_le hb
    rw [← one_div]
    apply (one_div_le_one_div_of_le hp (by linarith : B ≤ 4*B)).trans
    rw [one_div]
    exact imaginary_gap hp h r
  have hu := (Complex.re_le_norm _).trans (outside_close h)
  rw [Complex.add_re,Complex.one_re] at hu
  apply le_trans _ (Complex.re_le_norm _)
  rw [Complex.sub_re,Complex.ofReal_re]
  rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 4*B)]
  nlinarith

theorem other_gap (ha : 0 < a) (ha' : a ≤ 1) (hz : Acceptable B z) :
    a^8/3 ≤ ‖extraPole a-invertPole z‖ := by
  rcases hz with ⟨s,_,_,rfl⟩|h
  · exact circle_gap ha ha' (imaginary_size _)
  have hu := (Complex.re_le_norm _).trans (outside_close h)
  rw [Complex.add_re,Complex.one_re] at hu
  apply le_trans _ (Complex.re_le_norm _)
  rw [Complex.sub_re,show (extraPole a).re = 1 by
    rw [extraPole,Complex.add_re,Complex.mul_re,Complex.ofReal_im,Complex.I_re]; simp]
  linarith only [hu,pow_le_one₀ ha.le ha' (n := 8)]

end DrumProof.Grid.Frequency
