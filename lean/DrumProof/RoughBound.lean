-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.RoughChange
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

namespace Rough
open Local Flat Boundary
variable {m : ℕ} {S D K T : Set (E m)} {w c t θ H ρ s γ : ℝ}

def Good (K D : Set (E m)) (H ρ : ℝ) : Prop :=
  ∀ x, Zone K H x → x ∉ D → Plane K H ρ x

theorem Good.mono {H' ρ' : ℝ} (h : Good K D H ρ) (hh : H' ≤ H) (hr : ρ ≤ ρ') :
    Good K D H' ρ' := by
  rintro x ⟨z,hz,hzx⟩ hx
  obtain ⟨v,a,hv,hp⟩ := h x ⟨z,hz,hzx.trans_le hh⟩ hx
  refine ⟨v,a,hv,?_⟩
  intro y hy
  obtain ⟨h₁,h₂⟩ := hp y (ball_subset_ball hh hy)
  exact ⟨h₁,fun h => (sub_le_sub_left hr a).trans (h₂ h)⟩

def Budget (m : ℕ) (w c t H ρ C : ℝ) : Prop :=
  ∀ {S K D : Set (E m)} (ho : IsOpen S), volume S ≠ ⊤ →
    IsOpen K → K ⊆ S → IsOpen D → volume D ≠ ⊤ → Good K D H ρ →
    LocalBound ho.measurableSet 0 (1/4) (volume.restrict (S \ K)) (tube_measurable K (3*w))
      c t (C*(vol (S \ K) + vol D))

/-- An arbitrarily small error relative to the positive gain, at a finite
price per unit of excess and exceptional volume. -/
theorem budget (m : ℕ) [NeZero m] (hw : 4 ≤ w) (hθ : 0 < θ) :
    ∃ c H ρ C : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < H ∧ 0 < ρ ∧ 0 < C ∧ Budget m w c (θ*c) H ρ C := by
  obtain ⟨A,c,H,ρ,hc,hc',hH,hρ,ha,hn,hface⟩ := faces m hw (show 0 < θ/16 by positivity)
  let t := θ*c
  have ht : 0 < t := mul_pos hθ hc
  rw [div_mul_eq_mul_div] at hface
  let s := min 1 (min (ρ/2) (t/64))
  have hs : 0 < s := by unfold s; positivity
  have hs' : 2*s ≤ ρ := (le_div_iff₀' two_pos).mp ((min_le_right _ _).trans (min_le_left _ _))
  have hs'' : s ≤ t/64 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨C,hC,happrox⟩ := approx m hs
  obtain ⟨B,hB,hcond⟩ := exception_rank m
  refine ⟨c,H,ρ,max C (B/(t/4)),hc,hc',hH,hρ,hC.trans_le (le_max_left _ _),?_⟩
  intro S K D ho hf hk hks hd hfd hgood
  have hS := ho.measurableSet
  obtain ⟨n,L,hl,hL⟩ := happrox hS hf hk.measurableSet
  obtain ⟨l,M,hm,hM⟩ := hcond hd.measurableSet hfd hS hf (show 0 < t/4 by positivity)
  obtain ⟨P,hP⟩ := combine L M
  refine ⟨n+l,P,?_,?_⟩
  · push_cast
    rw [mul_add]
    refine add_le_add (hl.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (vol_nonneg _))) ?_
    rw [← div_mul_eq_mul_div] at hm
    exact hm.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (vol_nonneg _))
  intro v hv hz
  obtain ⟨h₁,h₂⟩ := hP v hz
  obtain ⟨g,hg,hg',he⟩ := Local.signal hS hf hv
  let W := wallControl (1/4) (volume.restrict (S \ K)) v
  have hw' : ‖g‖ ≤ W := by
    apply le_of_sq_le_sq _ (by unfold W wallControl; positivity)
    rw [hg',wall_control_sq (by norm_num)]
    unfold W
    rw [wall_control_sq (by norm_num)]
    simp only [wallPenalty,integral_zero_measure,mul_zero,add_zero]
    exact le_add_of_nonneg_right (wall_penalty_nonneg (by norm_num) _ _)
  obtain ⟨T,ht',hf',hnear,u,hu,g',hg₀,hg₁,hg₂,hg₃⟩ := hL v hv h₁ g hg hw' A ha
  have hcomp := hface K D hk hd hgood ht' hf' (fun x hx => by
    obtain ⟨z,hz,hxz⟩ := hnear x hx
    exact ⟨z,hz,hxz.trans_le hs'⟩) u hu g' hg₀
  exact wall_le ht hc.le hc' hS hf hd.measurableSet hg he ha (hM v hv h₂)
    (move_mass hs (min_le_left _ _) hs'' ht hc.le hc' hk.measurableSet hd.measurableSet
      hS hks hw' hg₁ hg₂ hn hg₃ hcomp)

end Rough

end DrumProof.Grid.Frequency
