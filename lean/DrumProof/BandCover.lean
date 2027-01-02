-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.NestedLayers
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real

open Metric
open scoped ENNReal

variable {m : ℕ} {K : Set (E m)} {h a p : ℝ}

def annulusPrice (m : ℕ) (a : ℝ) := (44002:ℝ)^m / (packVolume m*a^m)

/-- A single list of centers suffices for all the nested bands.
At fixed radius, only a multiple of the unit tube volume times h^m
centers is needed, even when the frontier has positive volume. -/
theorem band_cover (hm : 1 ≤ m) (hf : volume (tube K 1) ≠ ⊤)
    (hp : vol (tube K 1) ≤ p) (hh : 1 ≤ h) (ha : 0 < a) (ha' : a ≤ 1) :
    ∃ (k : ℕ) (x : Fin k → E m), k ≤ annulusPrice m a*p*h^m ∧
      ∀ i : Fin (steps h), ∀ y ∈ annulus K (steps h) i.val, ∃ j, y ∈ closedBall (x j) a := by
  have hpos := zero_lt_one.trans_le hh
  have hn : (steps h : ℝ) ≤ 7001*h := by
    unfold steps
    linarith only [hh,Nat.ceil_lt_add_one (by positivity : 0 ≤ 7000*h)]
  obtain ⟨hu,hv⟩ := tube_volume hm hf (show 0 ≤ 22000*h by positivity)
  have hd : ∀ y ∈ tube K (21999*h), ball y (a/2) ⊆ tube K (22000*h) := by
    unfold tube
    intro y hy z hz
    obtain ⟨u,hu,hyu⟩ := mem_iUnion₂.mp hy
    refine mem_iUnion₂.mpr ⟨u,hu,mem_ball.mpr ?_⟩
    linarith only [dist_triangle z y u,mem_ball.mp hz,mem_ball.mp hyu,hh,ha']
  obtain ⟨k,x,hk,hc⟩ := pack_cover hm ha hu hd
  refine ⟨k,x,?_,?_⟩
  · have ht : 2*(22000*h+1) ≤ 44002*h := by linarith
    have he := (hk.trans hv).trans (mul_le_mul hp (pow_le_pow_left₀ (by positivity) ht m)
      (by positivity) ((vol_nonneg _).trans hp))
    rw [mul_pow] at he
    rw [annulusPrice,div_mul_eq_mul_div,div_mul_eq_mul_div,
      le_div_iff₀ (mul_pos (pack_pos m) (pow_pos ha m))]
    linarith only [he]
  intro i y hy
  apply hc
  have hi : (i.val:ℝ) < (steps h:ℝ) := by exact_mod_cast i.isLt
  have hy' := hy.1
  unfold tube at hy' ⊢
  obtain ⟨u,hu,hyu⟩ := mem_iUnion₂.mp hy'
  refine mem_iUnion₂.mpr ⟨u,hu,mem_ball.mpr ?_⟩
  linarith only [mem_ball.mp hyu,hn,hi,hh]

end DrumProof.Grid.Frequency
