-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.FlatGeometry
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

namespace Flat
variable {m : ℕ} {S : Set (E m)} {x y v u : E m} {r a η H ρ L κ : ℝ}


theorem zone_subset (hs : S ⊆ ball 0 r) (hr : H ≤ r) (hz : Zone S H x) :
    x ∈ ball 0 (2*r) := by
  obtain ⟨z,hz,h⟩ := hz
  exact mem_ball.mpr ((dist_triangle x z 0).trans_lt
    (by rw [dist_comm x z]; linarith only [mem_ball.mp (hs hz),hr,h]))

theorem union_budget (hm : 1 ≤ m) (s : Finset (E m)) (hl : 0 < L) (hk : 0 < κ) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, r₀ ≤ r →
      ∀ D : E m → E m → Set (E m),
      (∀ v ∈ s, ∀ u ∈ s, (r/L)^2 * vol (D v u) ≤ vol (ball (0:E m) (4*r))) →
      vol (⋃ v ∈ s, ⋃ u ∈ s, D v u) ≤ κ*r^(m-1) := by
  let C := vol (ball (0:E m) 1) * 4^m * L^2
  let r₀ := max 1 ((s.card : ℝ)^2 * C / κ)
  have hr₀ : 0 < r₀ := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨r₀,hr₀,?_⟩
  intro r hr D hd
  have hp := hr₀.trans_le hr
  have hd' (v) (hv : v ∈ s) (u) (hu : u ∈ s) :
      volume.real (D v u) ≤ C*r^m/r^2 := by
    have h := hd v hv u hu
    rw [Slice.ball_volume hm (by positivity),mul_pow,div_pow] at h
    unfold C
    change vol (D v u) ≤ _
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at h
    rw [le_div_iff₀ (by positivity)]
    linarith only [h]
  have hsum : vol (⋃ v ∈ s, ⋃ u ∈ s, D v u) ≤ ∑ _v ∈ s, ∑ _u ∈ s, C*r^m/r^2 := by
    unfold vol
    refine (measureReal_biUnion_finset_le (μ := volume) s _).trans ?_
    refine Finset.sum_le_sum fun v hv => ?_
    exact (measureReal_biUnion_finset_le (μ := volume) s _).trans
      (Finset.sum_le_sum (hd' v hv))
  apply hsum.trans
  simp only [Finset.sum_const,nsmul_eq_mul]
  have hc := (div_le_iff₀ hk).mp (show (s.card : ℝ)^2 * C / κ ≤ r from
    (le_max_right _ _).trans hr)
  rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
  have he : r^m = r*r^(m-1) := (mul_pow_sub_one (Nat.ne_of_gt hm) r).symm
  rw [he]
  linarith only [mul_le_mul_of_nonneg_right hc (show 0 ≤ r*r^(m-1) by positivity)]

end Flat

end DrumProof.Grid.Frequency
