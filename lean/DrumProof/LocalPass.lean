-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.LocalWindow
public import DrumProof.LocalAverage
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

namespace Local

/-- Choose a radius uniformly over all measurable sets and inputs. Averaging at
this radius absorbs the total commutator cost into the remaining half of the error. -/
theorem local_pass {m : ℕ} [NeZero m] {c t C : ℝ} (ht : 0 < t) (hc : 0 < C)
    {ι : Type} [Fintype ι] (B : ι → Operator m) (hb : ∀ i, Controlled (B i)) :
    ∃ R : ℝ, 0 < R ∧ ∀ {S D : Set (E m)} (hS : MeasurableSet S) (hD : MeasurableSet D)
      (u v g : RealSpace m),
      (∀ x : E m, massOn hS (cut x R u) + c * massOn hD (cut x R u) ≤
        ‖cut x R v‖^2 + t/2*‖cut x R g‖^2 + C*∑ i, cost (B i) R g x) →
      massOn hS u + c*massOn hD u ≤ ‖v‖^2 + t*‖g‖^2 := by
  let ε := t/2 / (C * ((Fintype.card ι : ℝ) + 1))
  have hε : 0 < ε := by unfold ε; positivity
  have hbudget : C * Fintype.card ι * ε ≤ t/2 := by
    have he : C * ((Fintype.card ι : ℝ) + 1) * ε = t/2 :=
      mul_div_cancel₀ _ (by positivity)
    linarith only [he,mul_pos hc hε]
  have hall : ∀ᶠ R : ℝ in atTop, ∀ i, ∀ g : RealSpace m, Integrable (cost (B i) R g) ∧
      (∫ x, cost (B i) R g x) ≤ ε*vol (ball (0 : E m) R)*‖g‖^2 := by
    refine eventually_all.mpr ?_
    intro i
    obtain ⟨R₀,_,h₀⟩ := hb i ε hε
    filter_upwards [eventually_ge_atTop R₀] with R hR
    exact h₀ R hR
  obtain ⟨R,hR,hB⟩ := ((eventually_gt_atTop (0 : ℝ)).and hall).exists
  refine ⟨R,hR,?_⟩
  intro S D hS hD u v g hloc
  have hball : Drum (ball (0 : E m) R) :=
    ⟨isOpen_ball,nonempty_ball.mpr hR,measure_ball_lt_top.ne⟩
  obtain ⟨hiS,heS⟩ := cut_mass_average hS u hR
  obtain ⟨hiD,heD⟩ := cut_mass_average hD u hR
  obtain ⟨hiv,hev⟩ := cut_average m v hR
  obtain ⟨hig,heg⟩ := cut_average m g hR
  have hi := integrable_finsetSum Finset.univ fun i _ => (hB i g).1
  have hint := integral_mono (hiS.fun_add (hiD.const_mul c))
    ((hiv.fun_add (hig.const_mul (t/2))).fun_add (hi.const_mul C)) hloc
  rw [integral_add hiS (hiD.const_mul c),
    integral_add (hiv.fun_add (hig.const_mul (t/2))) (hi.const_mul C),
    integral_add hiv (hig.const_mul (t/2)),integral_const_mul,integral_const_mul,
    integral_const_mul,integral_finsetSum _ (fun i _ => (hB i g).1),heS,heD,hev,heg] at hint
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => (hB i g).2
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hs
  apply le_of_mul_le_mul_left _ hball.vol_pos
  linarith only [hint,mul_le_mul_of_nonneg_left hs hc.le,
    mul_le_mul_of_nonneg_right hbudget (mul_nonneg hball.vol_pos.le (sq_nonneg ‖g‖))]

end Local

end DrumProof.Grid.Frequency
