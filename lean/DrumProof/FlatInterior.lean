-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.FlatExceptional
public import DrumProof.FlatThick
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

namespace Flat
variable {m : ℕ} {S : Set (E m)} {x y v u : E m} {r a η H ρ L κ : ℝ}

open LongSlab

abbrev Model (m : ℕ) := Set (E m) → ℝ → ℝ → E m → Prop

def Covered (P : Model m) (δ : ℝ) : Prop :=
  ∀ H ρ κ : ℝ, 0 < H → 0 < ρ → 0 < κ →
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, r₀ ≤ r → ∀ S : Set (E m),
      S ⊆ ball 0 r → IsOpen S → Convex ℝ S → δ*r^m ≤ vol S →
      ∃ D : Set (E m), IsOpen D ∧ volume D ≠ ⊤ ∧ vol D ≤ κ*r^(m-1) ∧
        ∀ x, Zone S H x → x ∉ D → P S H ρ x

theorem substantial_ball (hm : 1 ≤ m) (hmono : SurfaceMono m) (hco : ParallelCoarea m)
    (ha : InballArea m) {δ : ℝ} (hd : 0 < δ) :
    ∃ a : ℝ, 0 < a ∧ ∀ r : ℝ, 0 < r → ∀ S : Set (E m), S ⊆ ball 0 r →
      IsOpen S → Convex ℝ S → δ*r^m ≤ vol S → ∃ z, ball z (a*r) ⊆ S := by
  obtain ⟨C,hC,hB⟩ := boundary_tube hm hmono hco ha
  let a := min (1/2) (δ/4/C)
  have hap : 0 < a := by unfold a; positivity
  have h₁ : 2*a ≤ 1 := by linarith only [show a ≤ 1/2 from min_le_left _ _]
  have h₂ : a*C ≤ δ/4 := (le_div_iff₀ hC).mp (min_le_right _ _)
  refine ⟨a,hap,?_⟩
  intro r hr S hs ho hc h
  have hb := (hB (show 0 < 2*(a*r) by positivity)
    (show 2*(a*r) ≤ r by linarith only [mul_le_mul_of_nonneg_right h₁ hr.le]) hs ho hc).2
  rw [mul_div_cancel_left₀ _ two_ne_zero] at hb
  apply interior_ball
  refine hb.trans_lt (lt_of_lt_of_le ?_ h)
  have h₃ : 2*a*C < δ := by linarith
  rw [← mul_pow_sub_one (Nat.ne_of_gt hm) r]
  linarith only [mul_lt_mul_of_pos_right h₃ (show 0 < r*r^(m-1) by positivity)]

theorem small_angle (hH : 0 < H) (hρ : 0 < ρ) (ha : 0 < a) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ 2*H*η ≤ ρ ∧ 4*η ≤ a := by
  refine ⟨min 1 (min (ρ/(2*H)) (a/4)),by positivity,min_le_left _ _,?_,?_⟩
  · exact (le_div_iff₀' (by positivity)).mp ((min_le_right _ _).trans (min_le_left _ _))
  exact (le_div_iff₀' (by norm_num : (0:ℝ) < 4)).mp ((min_le_right _ _).trans (min_le_right _ _))

end Flat

end DrumProof.Grid.Frequency
