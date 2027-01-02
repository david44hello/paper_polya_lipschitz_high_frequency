-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.RoughBound
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

namespace Rough
open Local Flat Boundary
variable {m : ℕ} {S D K T : Set (E m)} {w c t θ H ρ s γ : ℝ}

open Phase.Channel
open scoped symmDiff
variable [NeZero m] {b : Bump m} {ε τ η U V C : ℝ}

/-- The two estimates can have different prices and tolerances. -/
structure Plan (b : Bump m) (w ε γ τ c t H ρ U V η : ℝ) : Prop where
  tune : Tuning b ε γ τ c t
  width : 32 ≤ w
  positive : 0 < γ
  radius : 0 < H
  margin : 0 < ρ
  cheap : errorCost m t γ 1 0 0 0 ≤ η
  smallRaw : γ ≤ t/6
  smallGain : γ ≤ τ*ε/2
  raw : Budget m w 0 (t/6) H ρ U
  gain : Budget m w c (τ*ε/2) H ρ V

omit [NeZero m] in
theorem Budget.reduce {H' ρ' c' t' : ℝ} (h : Budget m w c t H ρ U)
    (hh : H ≤ H') (hr : ρ' ≤ ρ) (hc : c' ≤ c) (ht : t ≤ t') :
    Budget m w c' t' H' ρ' U := by
  intro S K D ho hf hk hks hd hfd hp
  obtain ⟨n,L,hn,hL⟩ := h ho hf hk hks hd hfd (hp.mono hh hr)
  refine ⟨n,L,hn,?_⟩
  intro v hv hz
  exact (hL v hv hz).trans (add_le_add (sub_le_sub_left
    (mul_le_mul_of_nonneg_right hc (sq_nonneg _)) _) (mul_le_mul_of_nonneg_right ht (sq_nonneg _)))

theorem prepare (b : Bump m) (hw : 32 ≤ w) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ η : ℝ, 0 < η →
      ∃ γ τ c t H ρ U V : ℝ, Plan b w ε γ τ c t H ρ U V η := by
  let τ := b.gain/512
  have ht : 0 < τ := div_pos b.gain_pos (by norm_num)
  have hw' : 4 ≤ w := by linarith
  obtain ⟨c,H,ρ,V,hc,hc',hH,hρ,_,hb⟩ := budget m hw' (show 0 < τ^2/2 by positivity)
  let ε := c*τ
  have he : 0 < ε := mul_pos hc ht
  refine ⟨ε,he,?_⟩
  intro η hη
  let ζ := min (1/4) (min (τ*ε/2) (ε*b.gain/32))
  have hζ : 0 < ζ := by have := b.gain_pos; unfold ζ; positivity
  obtain ⟨t,γ,κ,ht',hu,hg,hg',hgt,hκ,hcost⟩ :=
    choose_error (m := m) zero_lt_one hζ hη
  obtain ⟨c₀,H₀,ρ₀,U,h₀,h₀',hH₀,hρ₀,_,hr⟩ :=
    budget m hw' (show 0 < t/6 by positivity)
  refine ⟨γ,τ,c,t,max H₀ H,min ρ₀ ρ,U,V,
    ⟨he,?_,hg.le,hg'.trans (min_le_left _ _),ht,hc,le_rfl,ht',hu,?_,?_⟩,
    hw,hg,lt_of_lt_of_le hH (le_max_right _ _),lt_min hρ₀ hρ,?_,hgt,
    hg'.trans ((min_le_right _ _).trans (min_le_left _ _)),?_,?_⟩
  · exact (mul_le_of_le_one_left ht.le hc').trans (by unfold τ; linarith only [b.gain_le])
  · unfold τ
    linarith only [b.gain_pos]
  · have h : γ ≤ ε*b.gain/32 := hg'.trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith only [h]
  · have h := hcost 1 1 zero_le_one (by simp) zero_lt_one
    simp only [one_pow,mul_one] at h
    unfold errorCost at *
    linarith only [h,hκ]
  · exact hr.reduce (le_max_left _ _) (min_le_left _ _) h₀.le
      (mul_le_of_le_one_right (by positivity) h₀')
  · exact hb.reduce (le_max_right _ _) (min_le_right _ _) le_rfl (by unfold ε; exact le_of_eq (by ring))

theorem Plan.rate (h : Plan b w ε γ τ c t H ρ U V η) :
    ∃ C : ℝ, 0 < C ∧ ∀ p v a : ℝ, 0 ≤ p → 0 ≤ v → 0 ≤ a →
      errorCost m t γ p v (U*(v+a)) (V*(v+a)) + debitRate (m+1) γ (1/4)*v ≤
        η*p+C*(v+a) := by
  let L := 8*γ*bandPrice m + 6*tailConstant m + debitRate (m+1) γ (1/4)
  let M := 6*U+12*V
  refine ⟨|L|+|M|+1,by positivity,?_⟩
  intro p v a hp hv ha
  have h₁ : L*v ≤ |L| * (v+a) :=
    mul_le_mul (le_abs_self _) (le_add_of_nonneg_right ha) hv (abs_nonneg _)
  have h₂ := mul_le_mul_of_nonneg_right (le_abs_self M) (add_nonneg hv ha)
  have h₃ := mul_le_mul_of_nonneg_right h.cheap hp
  unfold L M at *
  unfold errorCost tubeRate at *
  linarith only [h₁,h₂,h₃,hv,ha]

end Rough

end DrumProof.Grid.Frequency
