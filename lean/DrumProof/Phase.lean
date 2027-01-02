-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Interval.Set.Nat
public import Mathlib.Data.Set.Card
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Phase
open Set Real

/-- The lifted angle is half the unitary eigenangle, so crossings are multiples of π. -/
def crossings (θ : ℝ → ℝ) (l : ℝ) :=
  {x ∈ Ioo 0 l | ∃ n : ℕ, θ x = n * π}

def remainderAngle (z : ℝ) := z - (⌊z / π⌋₊ : ℝ) * π

theorem remainder_bounds {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ remainderAngle z ∧ remainderAngle z < π := by
  have ha := (le_div_iff₀ pi_pos).mp (Nat.floor_le (div_nonneg hz pi_pos.le))
  have hb := (div_lt_iff₀ pi_pos).mp (Nat.lt_floor_add_one (z / π))
  unfold remainderAngle
  constructor <;> linarith

variable {l : ℝ} {θ : ℝ → ℝ}

/-- Count all interior crossings, including branches starting at zero without counting their
initial value. A terminal crossing is excluded. -/
theorem crossing_count (hl : 0 < l) (hc : ContinuousOn θ (Icc 0 l))
    (hm : StrictMonoOn θ (Icc 0 l)) (hi : θ 0 ∈ Ico 0 π)
    (he : ∀ n : ℕ, θ l ≠ n * π) :
    (crossings θ l).ncard = ⌊θ l / π⌋₊ := by
  have h₀ : (0:ℝ) ∈ Icc 0 l := left_mem_Icc.mpr hl.le
  have h₁ : l ∈ Icc 0 l := right_mem_Icc.mpr hl.le
  have hp := hi.1.trans_lt (hm h₀ h₁ hl)
  have hnp := div_nonneg hp.le pi_pos.le
  let N := ⌊θ l / π⌋₊
  have hlev (x) (hx : x ∈ crossings θ l) : ∃ n : ℕ, θ x = n * π := hx.2
  choose f hf using hlev
  suffices (crossings θ l).ncard = (Ioc 0 N).ncard by simpa [N] using this
  refine Set.ncard_congr f ?_ ?_ ?_
  · intro x hx
    have hxx : x ∈ Icc 0 l := Ioo_subset_Icc_self hx.1
    have hpos := hi.1.trans_lt (hm h₀ hxx hx.1.1)
    have hlt := hm hxx h₁ hx.1.2
    rw [hf x hx] at hpos hlt
    refine ⟨?_,(Nat.le_floor_iff hnp).mpr ((le_div_iff₀ pi_pos).mpr hlt.le)⟩
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn, Nat.cast_zero,zero_mul] at hpos
    exact lt_irrefl _ hpos
  · intro x y hx hy hxy
    apply hm.injOn (Ioo_subset_Icc_self hx.1) (Ioo_subset_Icc_self hy.1)
    rw [hf x hx,hf y hy,hxy]
  · intro n hn
    have hstart : θ 0 < n * π := by
      have h1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hn.1)
      exact hi.2.trans_le (le_mul_of_one_le_left pi_pos.le h1)
    have hstop : (n : ℝ)*π < θ l :=
      lt_of_le_of_ne ((le_div_iff₀ pi_pos).mp ((Nat.le_floor_iff hnp).mp hn.2)) (he n).symm
    obtain ⟨x,hx,hxt⟩ := intermediate_value_Icc hl.le hc
      (show (n : ℝ) * π ∈ Icc (θ 0) (θ l) from ⟨hstart.le,hstop.le⟩)
    have hxin : x ∈ crossings θ l := by
      refine ⟨⟨lt_of_le_of_ne hx.1 ?_,lt_of_le_of_ne hx.2 ?_⟩,n,hxt⟩
      · rintro rfl
        exact hstart.ne hxt
      · rintro rfl
        exact hstop.ne hxt.symm
    refine ⟨x,hxin,?_⟩
    have heq := mul_right_cancel₀ pi_pos.ne' ((hf x hxin).symm.trans hxt)
    exact Nat.cast_injective heq

/-- Sum of lifted branches, with multiplicity. -/
def total {n : ℕ} (θ : Fin n → ℝ → ℝ) (x : ℝ) := ∑ i, θ i x

/-- The finite interval transfer formula for strictly increasing lifted half-angles. -/
theorem transfer {n : ℕ} (hl : 0 < l) (θ : Fin n → ℝ → ℝ)
    (hc : ∀ i, ContinuousOn (θ i) (Icc 0 l))
    (hm : ∀ i, StrictMonoOn (θ i) (Icc 0 l))
    (hi : ∀ i, θ i 0 ∈ Ico 0 π)
    (he : ∀ i (m : ℕ), θ i l ≠ m * π) :
    π * (∑ i, (crossings (θ i) l).ncard : ℕ) +
      ∑ i, remainderAngle (θ i l) = total θ l := by
  rw [Nat.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [crossing_count hl (hc i) (hm i) (hi i) (he i), remainderAngle]
  ring

/-- Integration of the phase speed, allowing an upper estimate for the generator trace. -/
theorem speed {n : ℕ} (hl : 0 < l) (θ : Fin n → ℝ → ℝ)
    (hc : ∀ i, ContinuousOn (θ i) (Icc 0 l))
    (hm : ∀ i, StrictMonoOn (θ i) (Icc 0 l))
    (hi : ∀ i, θ i 0 ∈ Ico 0 π)
    (he : ∀ i (m : ℕ), θ i l ≠ m * π)
    (hd : DifferentiableOn ℝ (total θ) (Ioo 0 l))
    {v : ℝ} (hs : ∀ x ∈ Ioo 0 l, deriv (total θ) x ≤ v) :
    π * (∑ i, (crossings (θ i) l).ncard : ℕ) +
      ∑ i, remainderAngle (θ i l) ≤ total θ 0 + l * v := by
  rw [transfer hl θ hc hm hi he]
  have hcont : ContinuousOn (total θ) (Icc 0 l) :=
    continuousOn_finsetSum _ fun i _ => hc i
  have h := (convex_Icc (0:ℝ) l).image_sub_le_mul_sub_of_deriv_le hcont
    (by rwa [interior_Icc]) (C := v) (by rwa [interior_Icc])
    0 (left_mem_Icc.mpr hl.le) l (right_mem_Icc.mpr hl.le) hl.le
  linarith

/-- Summation across cuts. Entry 0 has zero phase. The last exit may be discarded. -/
theorem telescope (n : ℕ) (turns : ℕ → ℕ) (cost advance entry : ℕ → ℝ)
    (hstart : entry 0 = 0) (hstop : 0 ≤ entry n)
    (h : ∀ j < n, π * turns j + entry (j+1) ≤ entry j + advance j + cost j) :
    π * (∑ j ∈ Finset.range n, turns j : ℕ) ≤ ∑ j ∈ Finset.range n, (advance j + cost j) := by
  have ht : ∀ m ≤ n, π * (∑ j ∈ Finset.range m, turns j : ℕ) + entry m ≤
      ∑ j ∈ Finset.range m, (advance j + cost j) := by
    intro m
    induction m with
    | zero => simp [hstart]
    | succ m ih =>
      intro hm
      rw [Finset.sum_range_succ,Finset.sum_range_succ,Nat.cast_add,mul_add]
      linarith only [ih (by omega), h m hm]
  exact (le_add_of_nonneg_right hstop).trans (ht n le_rfl)

end DrumProof.Phase
