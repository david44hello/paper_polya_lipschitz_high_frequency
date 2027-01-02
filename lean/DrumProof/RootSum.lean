-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.PartialKernel
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real

open Complex (I)

def ImaginaryPole (B : ℝ) (z : ℂ) : Prop :=
  ∃ s : ℝ, B⁻¹ ≤ |s| ∧ |s| ≤ B ∧ z = ↑s*I

theorem root_constant : 1 ≤ π * √2 :=
  one_le_mul_of_one_le_of_one_le (by linarith [Real.one_le_pi_div_two]) (by simp)

private theorem weight_bound {r x w : ℝ} (hr : 0 < r) (hx : 1 ≤ x) (hw : 0 ≤ w) :
    r*w*(√(r*x))⁻¹ / (π*√2) ≤ √r*w := by
  have hh := zero_lt_one.trans_le hx
  refine (div_le_self (by positivity) root_constant).trans ?_
  rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  have hl : √r ≤ √(r*x) := sqrt_le_sqrt (le_mul_of_one_le_right hr.le hx)
  linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ √r*w by positivity),
    congrArg (fun t => t*w) (sq_sqrt hr.le)]

theorem root_fraction (n : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (p : Fractions ι),
      Fintype.card ι ≤ 8*n*(n+1) ∧ p.cost ≤ 9*(2^n:ℝ)^2 ∧
      (∀ i, ImaginaryPole (2^n) (p.z i)) ∧
      ∀ y : ℝ, |y| ≤ 1 → ‖p.val y - ↑(√(max y 0))‖ ≤ 1016*(3/4:ℝ)^n := by
  obtain ⟨k,hk,x,w,hx,hw,ho,h⟩ := symmetric_panels n
  let ι := Fin (2*n) × Fin k
  let B : ℝ := 2^n
  let r : Fin (2*n) → ℝ := fun j => B⁻¹ * 2^j.val
  let s : ι → ℝ := fun i => r i.1 * x i.2
  let u : ι → ℝ := fun i => r i.1 * w i.2 * (√(s i))⁻¹ / (π*√2)
  have hb : 1 ≤ B := one_le_pow₀ (by norm_num)
  have hp := zero_lt_one.trans_le hb
  have he : B⁻¹ * 2^(2*n) = B := by
    unfold B
    rw [two_mul,pow_add,← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]
  have hr (j) : 0 < r j := by unfold r; positivity
  have hl (i) : B⁻¹ ≤ s i := by
    apply le_trans _ (le_mul_of_one_le_right (hr i.1).le (hx i.2).1)
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
  have hh (i) : s i ≤ B := by
    refine (mul_le_mul_of_nonneg_left (hx i.2).2 (hr i.1).le).trans ?_
    unfold r
    rw [mul_assoc,← pow_succ]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show i.1.val+1 ≤ 2*n from i.1.isLt)) (by positivity : 0 ≤ B⁻¹)).trans_eq he
  have hs i := (inv_pos.mpr hp).trans_le (hl i)
  have hu (i : ι) : 0 ≤ u i := by
    have := hr i.1
    have := hw i.2
    unfold u
    positivity
  have hm : ∑ i, u i ≤ 3*B := by
    unfold ι at *
    rw [Fintype.sum_prod_type]
    have hg := panel_mass B⁻¹ (2*n)
    rw [he] at hg
    apply le_trans _ (hg.trans (mul_le_mul_of_nonneg_left (show √B ≤ B by nlinarith [sq_sqrt hp.le]) (by norm_num)))
    refine Finset.sum_le_sum fun j _ => ?_
    exact (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      weight_bound (hr j) (hx i).1 (hw i)).trans_eq (by rw [← Finset.mul_sum,ho,mul_one])
  refine ⟨ι ⊕ ι,inferInstance,Fractions.pair s u,?_,?_,?_,?_⟩
  · simp only [ι,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    nlinarith [Nat.mul_le_mul_left n hk]
  · refine (Fractions.pair_cost s u hs hu).trans ?_
    have ht (i) : u i + 2*u i*s i ≤ u i * (3*B) := by
      linarith only [mul_le_mul_of_nonneg_left (hh i) (hu i),mul_le_mul_of_nonneg_left hb (hu i)]
    apply (Finset.sum_le_sum fun i _ => ht i).trans
    rw [← Finset.sum_mul]
    exact (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ 3*B)).trans_eq
      (by unfold B; ring)
  · rintro (i|i)
    · exact ⟨s i,by rw [abs_of_pos (hs i)]; exact hl i,by rw [abs_of_pos (hs i)]; exact hh i,rfl⟩
    exact ⟨-s i,by rw [abs_neg,abs_of_pos (hs i)]; exact hl i,
      by rw [abs_neg,abs_of_pos (hs i)]; exact hh i,by simp [Fractions.pair]⟩
  intro y hy
  have hu' (i) : u i * ((y^2+s i*y)/(y^2+s i^2)) =
      (r i.1*w i.2) * ratKernel y (s i) / (π*√2) := by unfold ratKernel u; ring
  rw [Fractions.pair_val y s u hs,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  simp_rw [hu']
  rw [← Finset.sum_div,Fintype.sum_prod_type,div_sub' (by positivity),abs_div,
    abs_of_pos (by positivity : 0 < π*√2),abs_sub_comm]
  exact (div_le_self (abs_nonneg _) root_constant).trans (h y hy)

end DrumProof.Grid.Frequency
