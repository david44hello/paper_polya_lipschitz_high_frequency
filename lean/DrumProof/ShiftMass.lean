-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.SobolevShift
public import DrumProof.Band
public import DrumProof.SectionSpace
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory

set_option autoImplicit false

namespace BV

/-- A test of low energy retains a sixteenth of its mass on the overlap
with any translate of the drum by a vector of norm at most one. -/
theorem shift_mass {d : ℕ} {U : Set (E d)} (hU : Drum U)
    {q : E d} (hq : ‖q‖ ≤ 1)
    {u : E d → ℝ} (hu : u ∈ testFunctions U) (he : energy u < 3/2 * mass u) :
    mass u / 16 ≤ ∫ x in (U ∩ shift U q), (u x)^2 := by
  let A := U ∩ shift U q
  have hA : MeasurableSet A := by
    unfold A
    rw [shift_preimage]
    exact hU.1.measurableSet.inter (hU.1.measurableSet.preimage (measurable_id.add measurable_const))
  let v := fun x => u (x-q)
  have hm : MemLp u 2 := hu.1.continuous.memLp_of_hasCompactSupport hu.2.1
  have hv : MemLp v 2 := hm.comp_measurePreserving (measurePreserving_sub_right volume q)
  have hmass : (∫ x, v x ^ 2) = mass u := by
    simpa only [v,mass,sub_eq_add_neg] using
      integral_add_right_eq_self (μ := volume) (fun x => u x ^ 2) (-q)
  -- Polarization gives twice the correlation with the translate.
  let G := fun x => u x ^ 2 + v x ^ 2 - (u x - v x)^2
  have hadd : Integrable (fun x => u x ^ 2 + v x ^ 2) := hm.integrable_sq.add hv.integrable_sq
  have hgap : Integrable (fun x => (u x - v x)^2) := (hm.sub hv).integrable_sq
  have hlower : mass u / 2 ≤ ∫ x, G x := by
    have hp : 0 ≤ energy u := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hdiff : (∫ x, (u x - v x)^2) ≤ energy u :=
      (Translation.smooth_sq hu q).trans (mul_le_of_le_one_left hp (pow_le_one₀ (norm_nonneg _) hq))
    unfold G
    rw [integral_sub hadd hgap,integral_add hm.integrable_sq hv.integrable_sq,hmass]
    change mass u / 2 ≤ mass u + mass u - _
    linarith only [he,hdiff]
  have hpoint (x : E d) : G x ≤ 4 * A.indicator (fun y => u y ^ 2) x + 1/4 * v x ^ 2 := by
    unfold G
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx]
      linarith only [sq_nonneg (2 * u x - v x / 2)]
    rw [indicator_of_notMem hx]
    have hs (y : E d) (hy : u y ≠ 0) : y ∈ U := hu.2.2 (subset_tsupport _ hy)
    have hz : u x * v x = 0 := by
      by_contra hn
      exact hx ⟨hs x (left_ne_zero_of_mul hn),x-q,hs (x-q) (right_ne_zero_of_mul hn),
        sub_add_cancel x q⟩
    linarith only [hz,sq_nonneg (v x)]
  have hi := (hm.integrable_sq.indicator hA).const_mul (4:ℝ)
  have hj := hv.integrable_sq.const_mul (1/4:ℝ)
  have hbound : mass u / 2 ≤ ∫ x, 4 * A.indicator (fun y => u y ^ 2) x + 1/4 * v x ^ 2 :=
    hlower.trans (integral_mono (hadd.sub hgap) (hi.add hj) hpoint)
  rw [integral_add hi hj,integral_const_mul,integral_const_mul,integral_indicator hA,hmass] at hbound
  linarith only [hbound]

end BV

end DrumProof.Grid.Frequency
