-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.MobiusFormula
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real

def simpleGap (n : ℕ) := (4*(2:ℝ)^(5*n))⁻¹
def simpleCost (n : ℕ) := (2:ℝ)^(26*n+17)

theorem gap_pos (n : ℕ) : 0 < simpleGap n := by unfold simpleGap; positivity
theorem cost_pos (n : ℕ) : 0 < simpleCost n := by unfold simpleCost; positivity

theorem gap_small (n : ℕ) : simpleGap n ≤ 1 := by
  apply inv_le_one_of_one_le₀
  exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))

theorem gap_power (n : ℕ) : simpleGap n ≤ ((2/3:ℝ)^n)^2 / 3 := by
  rw [simpleGap,mul_inv,← pow_mul,show n*2 = 2*n by omega,pow_mul (2/3:ℝ),
    pow_mul (2:ℝ),← inv_pow]
  have hh := pow_le_pow_left₀ (by positivity : 0 ≤ ((2:ℝ)^5)⁻¹)
    (by norm_num : ((2:ℝ)^5)⁻¹ ≤ (2/3:ℝ)^2) n
  linarith only [hh,pow_nonneg (by positivity : 0 ≤ ((2:ℝ)^5)⁻¹) n]

theorem cost_scale {b c : ℝ} (n : ℕ) (hb : 0 ≤ b)
    (h : b+c ≤ 3*(2:ℝ)^(21*n+12)) : b+2*(c/simpleGap n) ≤ simpleCost n := by
  have hh := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 2*(4*(2:ℝ)^(5*n)))
  have hs := mul_le_mul_of_nonneg_left (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := 5*n)) hb
  have he : simpleCost n = 32*(2:ℝ)^(21*n+12)*2^(5*n) := by
    rw [simpleCost,show 26*n+17 = (5+(21*n+12))+5*n by omega,pow_add,pow_add _ 5]
    norm_num
  rw [he,simpleGap,div_inv_eq_mul]
  linarith only [hb,hh,hs,show 0 ≤ (2:ℝ)^(21*n+12)*2^(5*n) by positivity]

/-- Quantitative simple fractions in the spectral coordinate. The last
bound records separation from the additional pole used for damping. -/
theorem rational_scale (n : ℕ) :
    ∃ (k : ℕ) (b : ℂ) (c z : Fin k → ℂ), k ≤ 244*(n+1)^2 ∧
      (∀ r : ℝ, 0 ≤ r → ‖rational b c z r - ↑(f r)‖ ≤ 4071*(2/3:ℝ)^n) ∧
      (∀ i, ‖z i‖ ≤ 2) ∧ (∀ i, ∀ r : ℝ, 0 ≤ r → simpleGap n ≤ ‖(r:ℂ)-z i‖) ∧
      (∀ a : ℝ, 0 < a → a ≤ 1 → ∀ i, a^8/3 ≤ ‖extraPole a-z i‖) ∧
      ‖b‖ + 2*((∑ i, ‖c i‖)/simpleGap n) ≤ simpleCost n := by
  obtain ⟨ι,hι,p,hk,hc,hz,he⟩ := transformed_fraction n
  let e := (Fintype.equivFin ι).symm
  have hb : (1:ℝ) ≤ 2^(5*n) := one_le_pow₀ (by norm_num)
  refine ⟨Fintype.card ι,p.convert.b,p.convert.c ∘ e,p.convert.z ∘ e,hk,?_,
    fun i => pole_size (hz (e i)),fun i _ hr => real_gap hb (hz (e i)) hr,
    fun _ ha ha' i => other_gap ha ha' (hz (e i)),?_⟩
  · intro r hr
    have hh : rational p.convert.b (p.convert.c ∘ e) (p.convert.z ∘ e) r = p.val (parameter r) := by
      rw [← Fractions.converted hb hz hr,rational,Fractions.val]
      exact congrArg (p.convert.b + ·)
        (e.sum_comp (fun i => p.convert.c i / ((r:ℂ)-p.convert.z i)))
    rw [hh]
    exact he r hr
  rw [show (∑ i, ‖(p.convert.c ∘ e) i‖) = ∑ i, ‖p.convert.c i‖ from
    e.sum_comp (fun i => ‖p.convert.c i‖)]
  exact cost_scale n (norm_nonneg _) ((Fractions.convert_cost hz).trans
    (mul_le_mul_of_nonneg_left hc (by norm_num)))

end DrumProof.Grid.Frequency
