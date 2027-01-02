-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.WeakPole
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open scoped InnerProductSpace

variable {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Parseval transfers the uniform rational approximation error to a
symmetric operator diagonal in a real Hilbert basis. -/
theorem basis_rational [CompleteSpace H] (b : HilbertBasis ι ℝ H)
    {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i) {A τ δ M : ℝ} (g : RationalData A τ δ M)
    (T : H →ₗ[ℝ] H) (hs : T.IsSymmetric) (ht : ∀ i, T (b i) = f (r i) • b i)
    (P : Fin g.n → H →ₗ[ℝ] H)
    (hp : ∀ j i x, ⟪b i,P j x⟫_ℝ = (g.c j / ((r i:ℂ)-g.z j)).re * ⟪b i,x⟫_ℝ)
    (x : H) : ‖T x - (g.b.re • x + ∑ j, P j x)‖ ≤ (τ/4)^4 * ‖x‖ := by
  let y := T x - (g.b.re • x + ∑ j, P j x)
  have he (i : ι) : ⟪b i,y⟫_ℝ =
      (f (r i) - (rational g.b g.c g.z (r i)).re) * ⟪b i,x⟫_ℝ := by
    unfold y
    rw [inner_sub_right,← hs,ht,real_inner_smul_left,inner_add_right,
      real_inner_smul_right,inner_sum]
    simp only [hp,rational,Complex.add_re,Complex.re_sum,sub_mul,add_mul,Finset.sum_mul]
  change ‖y‖ ≤ _
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,← real_inner_self_eq_norm_sq y,← real_inner_self_eq_norm_sq x,
    ← b.tsum_inner_mul_inner y y,← b.tsum_inner_mul_inner x x,← tsum_mul_left]
  refine (b.summable_inner_mul_inner y y).tsum_le_tsum ?_
    ((b.summable_inner_mul_inner x x).mul_left _)
  intro i
  rw [real_inner_comm (b i) y,real_inner_comm (b i) x,← sq,← sq ⟪b i,x⟫_ℝ,he,mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [← sq_abs,abs_sub_comm]
  exact pow_le_pow_left₀ (abs_nonneg _)
    ((Complex.abs_re_le_norm _).trans (g.error (r i) (hr i))) 2

end DrumProof.Grid.Frequency
