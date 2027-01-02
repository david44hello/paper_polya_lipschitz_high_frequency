-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.SurfaceEight
public import DrumProof.StretchResults
public import DrumProof.CompactArea
public import DrumProof.NormalizeCount
public import DrumProof.NormalizeStack
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.LongSlab
open Set MeasureTheory Real Filter Metric Module
open Grid Grid.Frequency Barrier
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

variable {d : ℕ}

private theorem original_stack (hd : 2 ≤ d) (hs : UniformStacks d) {R : ℝ} (hR : 0 < R) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
      ∀ U : Set (E d), Body U → diam U / inradius U ≤ R →
      ∀ k : ℝ, K ≤ k * inradius U →
        let s := 4*(R+1)*inradius U
        1 ≤ s*k ∧ c*(s*k)^(d-1) ≤ deficit U k := by
  obtain ⟨v,hv,hvol⟩ := normalize_stack hd hR
  obtain ⟨c,K,hc,hK,hest⟩ := hs 2 v (by norm_num) hv
  obtain ⟨e,_,he,_⟩ := orthogonal_axes hd
  refine ⟨max K 1,c,by positivity,hc,?_⟩
  intro U hU ha k hk s
  have hr := hU.inradius_pos (by omega)
  have hs' : 0 < s := by unfold s; positivity
  have h₁ := (le_max_right K 1).trans hk
  have h₂ := (le_max_left K 1).trans hk
  have hx : k*inradius U ≤ s*k := by
    have h := le_mul_of_one_le_left (zero_le_one.trans h₁) (show 1 ≤ 4*(R+1) by linarith)
    unfold s
    linarith only [h]
  obtain ⟨p,hp,hy⟩ := hvol U hU ha e he
  let V := translateSet (dilateSet s⁻¹ U) p
  have h := hest V e hp hy 1 le_rfl (s*k) (h₂.trans hx)
  rw [stretch_one,normalize_count hU hs' p k,mul_one,mul_one] at h
  have hk' : 0 < s*k := zero_lt_one.trans_le (h₁.trans hx)
  have h₀ := axial_nonneg hp.1.2.2 e (show 0 ≤ 1/(s*k) by positivity)
  exact ⟨h₁.trans hx,(le_mul_of_one_le_right (by positivity)
    (le_add_of_nonneg_right (mul_nonneg hk'.le h₀))).trans h⟩

/-- The bounded-aspect comparison from the uniform stack estimate.
The integer in CompactPackets is an auxiliary scale for this deduction.
The proof does not require a choice of boundary centers. -/
theorem compact_of_stacks (hd : 2 ≤ d) (hi : InballArea d)
    (hs : UniformStacks d) : CompactPackets d := by
  intro R hR
  obtain ⟨K,c,hK,hc,hest⟩ := original_stack hd hs hR
  obtain ⟨B,hB,ha⟩ := compact_area hd hi hR
  refine ⟨π*c/2,6,1,B⁻¹,1,by positivity,by positivity,one_pos,by norm_num,?_⟩
  intro σ hσ _ η hη
  refine ⟨K,hK,?_⟩
  intro U hU hR' k hk n hn
  let s := 4*(R+1)*inradius U
  have hkp := pos_of_mul_pos_left (hK.trans_le hk) (hU.inradius_pos (by omega)).le
  obtain ⟨h₁,h₂⟩ := hest U hU hR' k hk
  let X := (s*k)^(d-1)
  have hx : 1 ≤ X := one_le_pow₀ h₁
  refine ⟨⌈X⌉₊,?_,?_⟩
  · apply le_trans _ (Nat.le_ceil X)
    rw [inv_mul_le_iff₀ hB]
    have hh := mul_le_mul_of_nonneg_right (ha U hU hR') (pow_nonneg hkp.le (d-1))
    unfold X s
    rw [mul_pow,← mul_assoc]
    exact hh
  have hceil : (⌈X⌉₊:ℝ) ≤ 2*X := by
    linarith only [hx,Nat.ceil_lt_add_one (zero_le_one.trans hx)]
  have hcount : (n : ℝ) ≤ count U (k^2) := Nat.cast_le.mpr (trial_count (by omega) hU.drum hn)
  have h₃ : 0 ≤ (1*σ+η)*(surface U*k^(d-1)) := by have := surface_nonneg U; positivity
  change c*X ≤ weyl d*vol U*k^d - count U (k^2) at h₂
  linarith only [mul_le_mul_of_nonneg_left (h₂.trans (sub_le_sub_left hcount _)) pi_pos.le,
    mul_le_mul_of_nonneg_left hceil (mul_pos pi_pos hc).le,h₃]

theorem surface_nine (hd : 3 ≤ d) (hi : InballArea d) (hs : FullSurface d)
    (hint : Slice.LineBound) (hm : SmallMotion d) : UniformSurface d := by
  have hd' : 2 ≤ d := by omega
  have hu := theorem_A10_1 hd' (directional_from_intervals hd' hint).2 (stack_area _) hm
  exact theorem_9_1 hd hs (compact_of_stacks hd' hi hu)

end DrumProof.LongSlab
