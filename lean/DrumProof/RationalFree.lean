-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.WeakPole
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Filter

variable {m : ℕ} {D : Set (E m)}

/-- Taking real parts of the rational approximation preserves its uniform
error bound for the free Fourier multiplier. -/
theorem rational_free (hD : MeasurableSet D) {A τ δ M : ℝ} (g : RationalData A τ δ M)
    (x : FourierSpace m) (P : Fin g.n → FourierSpace m)
    (hp : ∀ i, ∀ᵐ ξ, P i ξ = (g.c i / ((kin ξ:ℂ)-g.z i)).re • x ξ) :
    ‖(sectionMetric hD).free x - (g.b.re • x + ∑ i, P i)‖ ≤ (τ/4)^4 * ‖x‖ := by
  have ha : ∀ᵐ ξ, (g.b.re • x + ∑ i, P i) ξ = (rational g.b g.c g.z (kin ξ)).re • x ξ := by
    filter_upwards [Lp.coeFn_add (g.b.re • x) (∑ i, P i),Lp.coeFn_smul g.b.re x,
      Lp.coeFn_finsetSum Finset.univ P,ae_all_iff.mpr hp] with ξ h₁ h₂ h₃ hξ
    simp only [h₁,Pi.add_apply,h₂,Pi.smul_apply,h₃,Finset.sum_apply,hξ,
      rational,Complex.add_re,Complex.re_sum,add_smul,Finset.sum_smul]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub ((sectionMetric hD).free x) (g.b.re • x + ∑ i, P i),
    free_ae (hS := hD) x,ha] with ξ hs hf hr
  rw [hs,Pi.sub_apply,hf,hr,← sub_smul,norm_smul,Real.norm_eq_abs,abs_sub_comm]
  exact mul_le_mul_of_nonneg_right
    ((Complex.abs_re_le_norm _).trans (g.error (kin ξ) (sq_nonneg _))) (norm_nonneg _)

end DrumProof.Grid.Frequency
