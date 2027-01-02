-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.PanelSum
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real

open Complex (I)

/-- A sum of simple fractions. Indices may share a pole. -/
structure Fractions (ι : Type) where
  b : ℂ
  c : ι → ℂ
  z : ι → ℂ

namespace Fractions
variable {ι : Type} [Fintype ι]

def val (p : Fractions ι) (y : ℂ) := p.b + ∑ i, p.c i / (y - p.z i)
def cost (p : Fractions ι) := ‖p.b‖ + ∑ i, ‖p.c i‖

theorem cost_nonneg (p : Fractions ι) : 0 ≤ p.cost := by unfold cost; positivity

def pair (s : ι → ℝ) (u : ι → ℝ) : Fractions (ι ⊕ ι) where
  b := ∑ i, (u i : ℂ)
  c := Sum.elim (fun i => ↑(u i*s i)*(1+I)/2) (fun i => ↑(u i*s i)*(1-I)/2)
  z := Sum.elim (fun i => ↑(s i)*I) (fun i => -↑(s i)*I)

theorem split_quotient (y u : ℝ) {s : ℝ} (hs : 0 < s) :
    (u:ℂ) + (↑(u*s)*(1+I)/2)/((y:ℂ) - s*I) + (↑(u*s)*(1-I)/2)/((y:ℂ) - -↑s*I) =
      (↑(u * ((y^2+s*y)/(y^2+s^2))) : ℂ) := by
  have h₁ : (y:ℂ) - s*I ≠ 0 := by
    intro h
    have hh := congrArg Complex.im h
    simp at hh
    linarith
  have h₂ : (y:ℂ) - -↑s*I ≠ 0 := by
    intro h
    have hh := congrArg Complex.im h
    simp at hh
    linarith
  have h₃ : (y:ℂ)^2+(s:ℂ)^2 ≠ 0 := by
    exact_mod_cast (show y^2+s^2 ≠ 0 by positivity)
  push_cast
  rw [neg_mul,sub_neg_eq_add] at h₂ ⊢
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

theorem pair_val (y : ℝ) (s u : ι → ℝ) (hs : ∀ i, 0 < s i) :
    (pair s u).val y = ↑(∑ i, u i * ((y^2+s i*y)/(y^2+s i^2))) := by
  simp only [val,pair,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Complex.ofReal_sum]
  rw [← add_assoc,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => split_quotient y (u i) (hs i)

theorem pair_cost (s u : ι → ℝ) (hs : ∀ i, 0 < s i) (hu : ∀ i, 0 ≤ u i) :
    (pair s u).cost ≤ ∑ i, (u i + 2 * u i * s i) := by
  have hp : ‖1+I‖ ≤ 2 := (norm_add_le _ _).trans (by simp; norm_num)
  have hm : ‖1-I‖ ≤ 2 := (norm_sub_le _ _).trans (by simp; norm_num)
  simp only [cost,pair,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
  refine (add_le_add_left (norm_sum_le _ _) _).trans ?_
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := mul_nonneg (hu i) (hs i).le
  simp only [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hs i),
    abs_of_nonneg (hu i),Complex.norm_ofNat]
  linarith only [mul_le_mul_of_nonneg_left hp h,mul_le_mul_of_nonneg_left hm h]

end Fractions

end DrumProof.Grid.Frequency
