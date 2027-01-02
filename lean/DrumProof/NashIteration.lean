-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.ResolventCost
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Barrier
open Real Filter
open scoped InnerProductSpace Topology

/-- A short resolvent step lowers the permitted squared norm by a
factor Q. Its duration halves at successive levels. -/
def duration (n : ℕ) : ℝ := (2^n : ℝ)⁻¹ / 2

theorem duration_bounds (n : ℕ) : 0 < duration n ∧ duration n ≤ 1 := by
  have h : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
  unfold duration
  exact ⟨by positivity,by linarith only [inv_le_one_of_one_le₀ h]⟩

private theorem exp_step (n : ℕ) :
    (1+duration n)^2 * exp (2*(1-(2^n : ℝ)⁻¹)) ≤ exp (2*(1-(2^(n+1) : ℝ)⁻¹)) := by
  have hd := (duration_bounds n).1
  have h : 1+duration n ≤ exp (duration n) := by
    rw [add_comm]
    exact Real.add_one_le_exp _
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h 2)
    (exp_pos _).le).trans_eq ?_
  rw [sq,← Real.exp_add,← Real.exp_add,pow_succ,mul_inv]
  unfold duration
  congr 1
  ring

variable {F H : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {J : F →L[ℝ] H} {Q X : ℝ}

/-- Starting at a sufficiently fine level for a given f costs a
uniform factor since the sum of the durations is at most one. -/
theorem iterate_projection (w : FormModes J) (P : H → Prop) (hQ : 1 < Q) (hX : 0 < X)
    (step : ∀ (n : ℕ) (f : H), P f → ‖f‖^2 ≤ Q^(n+1)*X →
      ∃ g : H, P g ∧ ‖g‖^2 ≤ Q^n*X ∧
        projectionMass w f ≤ (1+duration n)^2 * projectionMass w g)
    (f : H) (hf : P f) : projectionMass w f ≤ exp 2 * X := by
  have h (n : ℕ) : ∀ v : H, P v → ‖v‖^2 ≤ Q^n*X →
      projectionMass w v ≤ exp (2*(1-(2^n : ℝ)⁻¹))*X := by
    induction n with
    | zero =>
      intro v _ hv
      simpa using (projectionMass_le w v).trans hv
    | succ n ih =>
      intro v hv hn
      obtain ⟨g,hg,hg',ht⟩ := step n v hv hn
      refine ht.trans ((mul_le_mul_of_nonneg_left (ih g hg hg') (sq_nonneg _)).trans ?_)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (exp_step n) hX.le
  obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hQ).eventually
    (eventually_ge_atTop (‖f‖^2 / X))).exists
  refine (h n f hf ((div_le_iff₀ hX).mp hn)).trans (mul_le_mul_of_nonneg_right ?_ hX.le)
  exact Real.exp_le_exp.mpr (by linarith only [show 0 ≤ (2^n : ℝ)⁻¹ by positivity])

/-- The high-frequency term takes at most half the next budget. -/
theorem nash_tail (hQ : 1 < Q) (hX : 0 ≤ X) {n : ℕ} {Z : ℝ}
    (hz : duration n * Z ≤ Q^(n+1)*X) :
    ((2*Q*2^n)^2)⁻¹ * Z ≤ Q^n * X / 2 := by
  have hp : 0 < Q := zero_lt_one.trans hQ
  have ht : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
  rw [inv_mul_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (duration_bounds n).1
  apply hz.trans
  calc
    Q^(n+1)*X = Q * (Q^n*X) := by ring
    _ ≤ Q * (Q * 2^n) * (Q^n*X) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact le_mul_of_one_le_right hp.le (one_le_mul_of_one_le_of_one_le hQ.le ht)
    _ = duration n * ((2*Q*2^n)^2 * (Q^n*X/2)) := by
      unfold duration
      field_simp

end DrumProof.Barrier
