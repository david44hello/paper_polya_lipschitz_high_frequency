-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.PoleSeparation
public import DrumProof.PoleBudget
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real

open Sampling

def parameter (r : ℝ) := (1-r)/(1+r)

theorem parameter_abs {r : ℝ} (hr : 0 ≤ r) : |parameter r| ≤ 1 := by
  rw [parameter,abs_div,abs_of_pos (show 0 < 1+r by positivity),div_le_iff₀ (by positivity)]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem exact_weight {r : ℝ} (hr : 0 ≤ r) :
    (↑(√(max (parameter r) 0)) : ℂ) * analyticFactor ((1-↑(parameter r))/2) = ↑(f r) := by
  have hd : 0 < 1+r := by positivity
  have he : 1-(1-parameter r)/2 = (1+r)⁻¹ := by unfold parameter; field_simp; ring
  have ht : (1:ℂ)-(1-↑(parameter r))/2 = ↑((1+r)⁻¹) := by exact_mod_cast he
  have hh : PanelKernel.root (↑((1+r)⁻¹) : ℂ) = ↑(√((1+r)⁻¹)) := by
    rw [PanelKernel.root,sqrt_eq_rpow,Complex.ofReal_cpow (inv_nonneg.mpr hd.le)]
    push_cast
    rfl
  rw [analyticFactor,ht,hh,← Complex.ofReal_inv,← Complex.ofReal_mul,
    Complex.ofReal_inj,sqrt_inv,inv_inv,← sqrt_mul (le_max_right _ _),f,
    max_mul_of_nonneg _ _ hd.le,parameter,div_mul_cancel₀ _ hd.ne',zero_mul]

theorem spectral_factor_error {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    ‖(↑(√(max (parameter r) 0)) : ℂ) * (factorFraction n).val (parameter r) - ↑(f r)‖ ≤
      7*(2/3:ℝ)^n := by
  have hy := parameter_abs hr
  have hl := (abs_le.mp hy).2
  by_cases hh : 0 ≤ parameter r
  · have he : ‖(1-(parameter r : ℂ))/2‖ ≤ 1/2 := by
      rw [norm_div,Complex.norm_ofNat,← Complex.ofReal_one,← Complex.ofReal_sub,
        Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ 1-parameter r)]
      linarith
    have ht : ‖(↑(√(max (parameter r) 0)) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]
      exact Real.sqrt_le_one.mpr (max_le hl zero_le_one)
    rw [← exact_weight hr,← mul_sub,norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) ht).trans (factor_approx n ?_ he)
    simpa using hy
  have ht : 1 ≤ r := by
    by_contra! h
    exact hh (div_pos (sub_pos.mpr h) (by positivity)).le
  rw [max_eq_right (le_of_not_ge hh),sqrt_zero,f,max_eq_right (by linarith : 1-r ≤ 0),
    sqrt_zero,Complex.ofReal_zero,zero_mul,sub_zero,norm_zero]
  positivity

theorem weight_error {ι : Type} [Fintype ι] (p : Fractions ι) (n : ℕ)
    (h : ∀ i, ImaginaryPole (2^(5*n)) (p.z i))
    (hp : ∀ y : ℝ, |y| ≤ 1 → ‖p.val y - ↑(√(max y 0))‖ ≤ 1016*(3/4:ℝ)^(5*n))
    {r : ℝ} (hr : 0 ≤ r) :
    ‖(p.product (factorFraction n)).val (parameter r) - ↑(f r)‖ ≤ 4071*(2/3:ℝ)^n := by
  have hd (i j) : p.z i ≠ (factorFraction n).z j := by
    intro he
    have hu := separated (h i) n j
    rw [he] at hu
    simp [factorFraction] at hu
    linarith
  have hy := parameter_abs hr
  have ha (i) := different (by positivity) (Or.inl (h i) : Acceptable _ (p.z i)) hy
  have hb (j) : (parameter r:ℂ) ≠ (factorFraction n).z j :=
    different zero_lt_one (Or.inr (sample_norm j)) hy
  rw [Fractions.product_val hd ha hb]
  apply (norm_sub_le_norm_sub_add_norm_sub _
    ((↑(√(max (parameter r) 0)) : ℂ) * (factorFraction n).val (parameter r)) _).trans
  rw [← sub_mul,norm_mul]
  have hu := mul_le_mul (hp _ hy) (factor_uniform n (show ‖(parameter r:ℂ)‖ ≤ 1 by simpa using hy))
    (norm_nonneg _) (by positivity)
  rw [pow_mul,mul_mul_mul_comm,← mul_pow] at hu
  have ht := pow_le_pow_left₀ (by positivity : 0 ≤ (3/4:ℝ)^5*(8/3)) (by norm_num :
    (3/4:ℝ)^5*(8/3) ≤ 2/3) n
  linarith only [hu,ht,spectral_factor_error hr n]

theorem transformed_fraction (n : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (p : Fractions ι),
      Fintype.card ι ≤ 244*(n+1)^2 ∧ p.cost ≤ 2^(21*n+12) ∧
      (∀ i, Acceptable (2^(5*n)) (p.z i)) ∧
      ∀ r : ℝ, 0 ≤ r → ‖p.val (parameter r) - ↑(f r)‖ ≤ 4071*(2/3:ℝ)^n := by
  obtain ⟨ι,hι,p,hc,hb,hz,h⟩ := root_fraction (5*n)
  refine ⟨ι ⊕ Fin (2*n+1),inferInstance,p.product (factorFraction n),?_,?_,?_,
    fun _ hr => weight_error p n hz h hr⟩
  · rw [Fintype.card_sum,Fintype.card_fin]
    apply (Nat.add_le_add_right hc _).trans
    ring_nf
    omega
  · have hd : (1:ℝ) ≤ 16^(2*n+1) := one_le_pow₀ (by norm_num)
    have hh := Fractions.product_cost (p := p) (q := factorFraction n) hd
      (fun i j => separated (hz i) n j)
    apply hh.trans
    apply (mul_le_mul (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 3*(16:ℝ)^(2*n+1)))
      (factor_cost n) (Fractions.cost_nonneg _) (by positivity)).trans
    rw [show (16:ℝ) = 2^4 by norm_num,show (8:ℝ) = 2^3 by norm_num,
      ← pow_mul,← pow_mul (2:ℝ) (5*n) 2,← pow_mul (2:ℝ) 3 n]
    have hu := mul_le_mul_of_nonneg_right (show (3:ℝ)*9*2^3 ≤ 2^8 by norm_num)
        (show 0 ≤ (2:ℝ)^(4*(2*n+1)+5*n*2+3*n) by positivity)
    rw [← pow_add,show 8 + (4*(2*n+1)+5*n*2+3*n) = 21*n+12 by omega] at hu
    rw [pow_add (2:ℝ) _ (3*n),pow_add (2:ℝ) _ (5*n*2)] at hu
    linarith only [hu]
  · rintro (i|i)
    · exact Or.inl (hz i)
    exact Or.inr (sample_norm i)

end DrumProof.Grid.Frequency
