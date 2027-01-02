-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.WallContraction
public import DrumProof.MeanDensity
public import DrumProof.NashFourier
public import DrumProof.NashIteration
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Filter Real Metric Barrier
open scoped ENNReal InnerProductSpace

variable {m : ℕ} {D : Set (E m)} {hD : MeasurableSet D}
    {σ : Measure (E m)} [IsFiniteMeasure σ]

def nashBudget (m : ℕ) : ℝ := 2 * vol (ball (0 : E m) 1) * (2 * (2:ℝ)^m)^m

theorem nashBudget_pos (m : ℕ) : 0 < nashBudget m := by
  have hv : 0 < vol (ball (0 : E m) 1) :=
    ENNReal.toReal_pos (measure_ball_pos (μ := volume) _ zero_lt_one).ne' measure_ball_lt_top.ne
  unfold nashBudget
  positivity

private theorem nash_low (m n : ℕ) (a : ℝ) :
    vol (ball (0 : E m) 1) * (2*(2:ℝ)^m*2^n)^m * a^2 =
      ((2:ℝ)^m)^n * (nashBudget m * a^2) / 2 := by
  rw [mul_pow (2*(2:ℝ)^m),← pow_mul,Nat.mul_comm n m,pow_mul]
  unfold nashBudget
  ring

theorem wall_projection_bound (hm : 1 ≤ m) (hf : volume D ≠ ⊤)
    (w : WallSpectrum hD σ) (f : sectionSpace hD)
    {a : ℝ} (ha : 0 < a) (hfa : oneMass f ≤ a) :
    projectionMass w.modes f ≤ exp 2 * (nashBudget m * a^2) := by
  let Q := (2:ℝ)^m
  let X := nashBudget m * a^2
  have hQ : 1 < Q := one_lt_pow₀ one_lt_two (by omega)
  have hX : 0 < X := mul_pos (nashBudget_pos _) (sq_pos_of_pos ha)
  refine iterate_projection w.modes (fun v => oneMass v ≤ a) hQ hX ?_ f hfa
  intro n v hv hn
  obtain ⟨hd,hd'⟩ := duration_bounds n
  obtain ⟨z,hz,he⟩ := form_resolvent w.J w.contract hd hd' v
  have hsol : Solves w.J (Barrier.duration n) v z := hz
  have h₁ := (wall_contraction (w := w) hf hd hd' hsol).trans hv
  refine ⟨w.J z,h₁,?_,hsol.projection hd w.modes⟩
  have hl : 0 < 2*Q*2^n := by unfold Q; positivity
  have ht := nash_fourier hm hf w z hl h₁
  have hc := nash_tail hQ hX.le (he.trans hn)
  have hb : vol (ball (0 : E m) 1) * (2*Q*2^n)^m * a^2 = Q^n*X/2 := nash_low m n a
  linarith only [ht,hc,hb]

/-- Uniform density for the spectrum below one, with a constant
independent of both the finite-volume section and the finite penalty.
The representative assertion is almost everywhere for volume. -/
theorem wall_density (hm : 1 ≤ m) (hf : volume D ≠ ⊤) (w : WallSpectrum hD σ) :
    ∀ᵐ x, ∑ i, ((w.e i).val x)^2 ≤ exp 2 * nashBudget m := by
  refine mean_density w.e (mul_pos (exp_pos _) (nashBudget_pos _)) ?_
  intro f a ha hfa
  rw [mul_assoc]
  exact wall_projection_bound hm hf w f ha hfa

end DrumProof.Grid.Frequency
