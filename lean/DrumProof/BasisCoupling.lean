-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.WeakPole
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open scoped InnerProductSpace

/-- The real and imaginary parts of the diagonal resolvent satisfy the coupled
weak equations against any test vector with the prescribed coefficients. -/
theorem basis_coupling {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (b : HilbertBasis ι ℝ H) {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i)
    {δ : ℝ} {z : ℂ} (hz : GoodPole δ z) (c : ℂ) (x X Y a d : H)
    (hx : ∀ i, ⟪b i,X⟫_ℝ = (c / ((r i:ℂ)-z)).re * ⟪b i,x⟫_ℝ)
    (hy : ∀ i, ⟪b i,Y⟫_ℝ = (c / ((r i:ℂ)-z)).im * ⟪b i,x⟫_ℝ)
    (ha : ∀ i, ⟪b i,d⟫_ℝ = (1-r i) * ⟪b i,a⟫_ℝ) :
    ⟪d,X⟫_ℝ = ⟪a,(1-z.re) • X + z.im • Y - c.re • x⟫_ℝ ∧
    ⟪d,Y⟫_ℝ = ⟪a,(1-z.re) • Y + (-z.im) • X - c.im • x⟫_ℝ := by
  have transfer (u v : H) (h : ∀ i, (1-r i) * ⟪b i,u⟫_ℝ = ⟪b i,v⟫_ℝ) :
      ⟪d,u⟫_ℝ = ⟪a,v⟫_ℝ := by
    rw [← b.tsum_inner_mul_inner d u,← b.tsum_inner_mul_inner a v]
    apply tsum_congr
    intro i
    rw [real_inner_comm (b i) d,ha,real_inner_comm (b i) a,mul_comm (1-r i),mul_assoc,h]
  have he (i : ι) : ((r i:ℂ)-z) * (c / ((r i:ℂ)-z)) = c :=
    mul_div_cancel₀ c (norm_pos_iff.mp (hz.1.trans_le (hz.2.2.2 _ (hr i))))
  constructor <;> apply transfer <;> intro i <;>
    simp only [inner_sub_right,inner_add_right,real_inner_smul_right,hx,hy]
  · have h := congrArg Complex.re (he i)
    simp only [Complex.mul_re,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im] at h
    linear_combination -⟪b i,x⟫_ℝ * h
  · have h := congrArg Complex.im (he i)
    simp only [Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im] at h
    linear_combination -⟪b i,x⟫_ℝ * h

end DrumProof.Grid.Frequency
