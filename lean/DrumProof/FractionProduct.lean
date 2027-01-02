-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.PartialKernel
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real

namespace Fractions

variable {ι κ : Type} [Fintype ι] [Fintype κ] {p : Fractions ι} {q : Fractions κ}
  {y : ℂ} {D : ℝ}

def product (p : Fractions ι) (q : Fractions κ) : Fractions (ι ⊕ κ) where
  b := p.b * q.b
  c := Sum.elim (fun i => p.c i * q.val (p.z i)) (fun j => q.c j * p.val (q.z j))
  z := Sum.elim p.z q.z

omit [Fintype ι] [Fintype κ] in
private theorem cross (h : ∀ i j, p.z i ≠ q.z j)
    (hp : ∀ i, y ≠ p.z i) (hq : ∀ j, y ≠ q.z j) (i : ι) (j : κ) :
    p.c i / (y-p.z i) * (q.c j / (y-q.z j)) =
      p.c i * (q.c j / (p.z i-q.z j)) / (y-p.z i) +
      q.c j * (p.c i / (q.z j-p.z i)) / (y-q.z j) := by
  have hu := sub_ne_zero.mpr (h i j)
  have hv := sub_ne_zero.mpr (hp i)
  have hw := sub_ne_zero.mpr (hq j)
  rw [show q.z j - p.z i = -(p.z i-q.z j) by ring,div_neg]
  field_simp
  ring

private theorem first_sum (p : Fractions ι) (q : Fractions κ) (y : ℂ) :
    (∑ i, p.c i * q.val (p.z i) / (y-p.z i)) =
      (∑ i, p.c i / (y-p.z i)) * q.b +
      ∑ i, ∑ j, p.c i * (q.c j / (p.z i-q.z j)) / (y-p.z i) := by
  rw [Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [val,mul_add,add_div,Finset.mul_sum,Finset.sum_div,div_mul_eq_mul_div]

theorem product_val (h : ∀ i j, p.z i ≠ q.z j)
    (hp : ∀ i, y ≠ p.z i) (hq : ∀ j, y ≠ q.z j) :
    (p.product q).val y = p.val y * q.val y := by
  have hh :
      (∑ i, p.c i / (y-p.z i)) * (∑ j, q.c j / (y-q.z j)) =
        (∑ i, ∑ j, p.c i * (q.c j / (p.z i-q.z j)) / (y-p.z i)) +
          ∑ j, ∑ i, q.c j * (p.c i / (q.z j-p.z i)) / (y-q.z j) := by
    rw [Finset.sum_mul,Finset.sum_comm (f := fun j i =>
      q.c j * (p.c i / (q.z j-p.z i)) / (y-q.z j)),← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => cross h hp hq i j
  rw [val,Fintype.sum_sum_type]
  simp only [product,Sum.elim_inl,Sum.elim_inr]
  rw [first_sum,first_sum,val,val,add_mul,mul_add,mul_add,hh]
  ring

theorem val_bound (hd : 1 ≤ D) (h : ∀ i, 1 ≤ D*‖y-p.z i‖) :
    ‖p.val y‖ ≤ D*p.cost := by
  have hh (i) : ‖p.c i/(y-p.z i)‖ ≤ D*‖p.c i‖ := by
    have he : 0 < ‖y-p.z i‖ := by
      by_contra! hn
      linarith only [h i,mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans hd) hn]
    rw [norm_div,div_le_iff₀ he]
    linarith only [mul_le_mul_of_nonneg_right (h i) (norm_nonneg (p.c i))]
  rw [val,cost,mul_add,Finset.mul_sum]
  exact (norm_add_le _ _).trans (add_le_add (le_mul_of_one_le_left (norm_nonneg _) hd)
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hh i)))

private theorem residue_cost (hd : 1 ≤ D) (h : ∀ i j, 1 ≤ D*‖p.z i-q.z j‖) :
    ∑ i, ‖p.c i * q.val (p.z i)‖ ≤ p.cost * (D*q.cost) := by
  have hh (i) : ‖p.c i * q.val (p.z i)‖ ≤ ‖p.c i‖ * (D*q.cost) := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (val_bound hd (h i)) (norm_nonneg _)
  apply (Finset.sum_le_sum fun i _ => hh i).trans
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (norm_nonneg _))
    (mul_nonneg (zero_le_one.trans hd) q.cost_nonneg)

theorem product_cost (hd : 1 ≤ D) (h : ∀ i j, 1 ≤ D*‖p.z i-q.z j‖) :
    (p.product q).cost ≤ 3*D*p.cost*q.cost := by
  have he : ∀ j i, 1 ≤ D*‖q.z j-p.z i‖ := fun j i => by rw [norm_sub_rev]; exact h i j
  have hb : ‖p.b‖ * ‖q.b‖ ≤ p.cost * q.cost := by
    unfold cost
    exact mul_le_mul (le_add_of_nonneg_right (by positivity))
      (le_add_of_nonneg_right (by positivity)) (norm_nonneg _) (by positivity)
  rw [cost,Fintype.sum_sum_type]
  simp only [product,Sum.elim_inl,Sum.elim_inr,norm_mul p.b]
  linarith only [residue_cost hd h,residue_cost hd he,hb,
    mul_le_mul_of_nonneg_right hd (mul_nonneg p.cost_nonneg q.cost_nonneg)]

end Fractions

end DrumProof.Grid.Frequency
