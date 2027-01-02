-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.KernelTails
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real

variable {a : ℝ}

/-- Sum the integrals over adjacent panels. -/
theorem panel_partition (y : ℝ) (ha : 0 < a) (m : ℕ) :
    (∫ s in Ioc a (a*2^m), ratKernel y s) =
      ∑ j : Fin m, ∫ s in Ioc (a*2^j.val) (2*(a*2^j.val)), ratKernel y s := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h₀ : a ≤ a*2^m := le_mul_of_one_le_right ha.le (one_le_pow₀ (by norm_num))
    have h₁ : a*2^m ≤ 2*(a*2^m) := by linarith
    have hi := (small_tail y (ha.le.trans (h₀.trans h₁))).1
    have he := setIntegral_union (μ := volume) (f := ratKernel y)
      (show Disjoint (Ioc a (a*2^m)) (Ioc (a*2^m) (2*(a*2^m))) from disjoint_left.mpr
        (fun _ hx hy => hy.1.not_ge hx.2)) measurableSet_Ioc
        (hi.mono_set (Ioc_subset_Ioc ha.le h₁))
        (hi.mono_set (Ioc_subset_Ioc_left (ha.le.trans h₀)))
    rw [Ioc_union_Ioc_eq_Ioc h₀ h₁,ih] at he
    rw [Fin.sum_univ_castSucc,show a*2^(m+1) = 2*(a*2^m) by ring]
    exact he

theorem panel_mass (a : ℝ) (m : ℕ) :
    ∑ j : Fin m, √(a * 2^j.val) ≤ 3*√(a * 2^m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc,show a*2^(m+1) = 2*(a*2^m) by ring,sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    have hu : 4 ≤ 3 * √2 := by nlinarith [sqrt_nonneg 2,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    simp only [Fin.val_castSucc,Fin.val_last]
    linarith only [ih,mul_le_mul_of_nonneg_right hu (sqrt_nonneg (a*2^m))]

theorem panel_total {k : ℕ} {x w : Fin k → ℝ} {D : ℝ} (hd : 0 ≤ D)
    (h : ∀ y : ℝ, ∀ r : ℝ, 0 < r →
      |(∫ t in Ioc r (2*r), ratKernel y t) - ∑ i, (r*w i)*ratKernel y (r*x i)| ≤ √r*D)
    (y : ℝ) (ha : 0 < a) (m : ℕ) :
    |(∫ s in Ioc a (a*2^m), ratKernel y s) -
      ∑ j : Fin m, ∑ i, (a*2^j.val*w i)*ratKernel y (a*2^j.val*x i)| ≤
      3*√(a*2^m)*D := by
  rw [panel_partition y ha,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun j _ => h y (a*2^j.val) (by positivity)).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (panel_mass a m) hd

theorem symmetric_panels (n : ℕ) :
    ∃ k ≤ 2*n+2, ∃ x w : Fin k → ℝ, (∀ i, x i ∈ Icc (1:ℝ) 2) ∧
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ ∀ y : ℝ, |y| ≤ 1 →
      |π*√2*√(max y 0) - ∑ j : Fin (2*n), ∑ i,
        ((2^n:ℝ)⁻¹*2^j.val*w i) * ratKernel y ((2^n:ℝ)⁻¹*2^j.val*x i)| ≤
        1016*(3/4:ℝ)^n := by
  obtain ⟨k,hk,x,w,hx,hw,ho,h⟩ := dyadic_rule (2*n)
  refine ⟨k,hk,x,w,hx,hw,ho,?_⟩
  intro y hy
  have he : (2^n:ℝ)⁻¹*2^(2*n) = 2^n := by
    rw [two_mul,pow_add,← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]
  have hh := panel_total (by positivity) h y (show 0 < (2^n:ℝ)⁻¹ by positivity) (2*n)
  rw [he] at hh
  have hu := tail_cut hy (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := n))
  have hs : 0 < √2 := by positivity
  have ht := sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have heq : √(2^n) = (√2)^n := by
    calc
      _ = √(((√2)^n)^2) := by rw [pow_right_comm,ht]
      _ = _ := Real.sqrt_sq (by positivity)
  have h₁ : (√(2^n))⁻¹ ≤ (3/4:ℝ)^n := by
    rw [heq,← inv_pow]
    exact pow_le_pow_left₀ (by positivity) ((inv_le_iff_one_le_mul₀ hs).2 (by nlinarith)) n
  have h₂ : √(2^n)*(2/3:ℝ)^(2*n+1) ≤ (3/4:ℝ)^n := by
    rw [heq,pow_succ,pow_mul,← mul_assoc,← mul_pow]
    exact (mul_le_of_le_one_right (by positivity) (by norm_num : (2/3:ℝ) ≤ 1)).trans
      (pow_le_pow_left₀ (by positivity) (by nlinarith) n)
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp hh).1,(abs_le.mp hh).2,
    (abs_le.mp hu).1,(abs_le.mp hu).2,h₁,h₂]

end DrumProof.Grid.Frequency
