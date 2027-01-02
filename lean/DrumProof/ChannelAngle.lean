-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.Channel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Phase.Channel
open Real Module

set_option autoImplicit false

variable {X : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    (A : MetricForm X) (K : LinearMap.BilinForm ℝ X) {t : ℝ}

theorem turn_factor (ht : 0 < t) :
    ((Channel.cot t : ℂ) + Complex.I) = (Channel.csc t : ℂ) *
      Complex.exp (↑(2 * Real.arctan (t/2)) * Complex.I) := by
  have h : 0 < 1 + (t/2)^2 := by positivity
  apply Complex.ext
  · simp [Complex.mul_re, Complex.exp_ofReal_mul_I_re, -Complex.ofReal_mul]
    rw [Real.cos_two_mul, Real.cos_arctan, div_pow, Real.sq_sqrt h.le]
    unfold Channel.cot Channel.csc
    field_simp
    ring
  · simp [Complex.mul_im, Complex.exp_ofReal_mul_I_im, -Complex.ofReal_mul]
    rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan, ← mul_div_assoc 2 (t/2),
      div_mul_div_comm, ← sq, Real.sq_sqrt h.le]
    unfold Channel.csc
    field_simp
    ring

theorem unwrap {x y θ p r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hp : p ≠ 0)
    (hθ : 0 < θ) (hθ' : θ < Real.pi)
    (hpos : 0 < p → x ≤ y ∧ y ≤ x + 2*Real.pi)
    (hneg : p < 0 → x - Real.pi ≤ y ∧ y ≤ x + Real.pi)
    (he : (↑(p*s) : ℂ) * Complex.exp (↑y * Complex.I) =
      (r : ℂ) * Complex.exp (↑(x+θ) * Complex.I)) :
    y + (if p < 0 then Real.pi else 0) = x + θ := by
  have hnorm : |p*s| = r := by
    simpa only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_mul, abs_of_pos hr] using congrArg norm he
  let z := y + (if p < 0 then Real.pi else 0)
  have hz : x ≤ z ∧ z ≤ x + 2*Real.pi := by
    dsimp [z]
    split
    · rename_i h
      obtain ⟨hl, hu⟩ := hneg h
      constructor <;> linarith only [hl, hu]
    · rename_i h
      simpa using hpos (lt_of_le_of_ne (le_of_not_gt h) hp.symm)
  have heq : Complex.exp (↑z * Complex.I) = Complex.exp (↑(x+θ) * Complex.I) := by
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne')
    refine Eq.trans ?_ he
    rw [← hnorm]
    dsimp [z]
    split
    · rename_i h
      rw [abs_of_neg (mul_neg_of_neg_of_pos h hs), Complex.ofReal_neg, Complex.ofReal_add,
        add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
      ring
    · rename_i h
      rw [abs_of_nonneg (mul_nonneg (le_of_not_gt h) hs.le), add_zero]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq
  have hz' : z = x + θ + (n : ℝ) * (2 * Real.pi) := by
    simpa using congrArg Complex.im hn
  have hlow : (-1 : ℝ) < n := by
    apply (mul_lt_mul_iff_left₀ Real.two_pi_pos).mp
    linarith only [hz.1, hz', hθ', Real.pi_pos]
  have hupp : (n : ℝ) < 1 := by
    apply (mul_lt_mul_iff_left₀ Real.two_pi_pos).mp
    linarith only [hz.2, hz', hθ]
  norm_cast at hlow hupp
  have hn0 : n = 0 := by omega
  simpa [hn0, z] using hz'

theorem turn_le (ht : 0 < t) : 2 * Real.arctan (t/2) ≤ t := by
  linarith only [Real.arctan_le_self (show 0 ≤ t/2 by positivity)]

end DrumProof.Phase.Channel
