-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.UnitTube
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real

open scoped ENNReal
variable {m : ℕ} {K S : Set (E m)} {L τ p B γ : ℝ} (hK : MeasurableSet K)

def tubeCost (m : ℕ) (L : ℝ) := nearConstant m * (2*(L+2))^m

theorem tube_near (hm : 1 ≤ m) (hf : volume (tube K 1) ≠ ⊤) (hp : vol (tube K 1) ≤ p)
    (ht : 0 < τ) (ht' : τ ≤ 1/2) (hl : 0 ≤ L) :
    nearApprox hK ((region_measurable hK L τ).diff hK) τ (tubeCost m L*p*rankCost (m+3) τ) := by
  let h := 1+|log τ|
  have hh : 1 ≤ h := le_add_of_nonneg_right (abs_nonneg _)
  have hpos := zero_lt_one.trans_le hh
  have hw : 0 ≤ nearConstant m := by
    unfold nearConstant
    have := weyl_pos (m+1)
    have := pack_pos m
    positivity
  obtain ⟨hu,hv⟩ := tube_volume hm hf (show 0 ≤ (L+1)*h by positivity)
  obtain ⟨k,hk,A,hA⟩ := near_volume hK ((region_measurable hK L τ).diff hK) hm ht ht'
    hu (fun _ hx => buffer hx)
  refine ⟨k,hk.trans ?_,A,hA⟩
  have he : (2*((L+1)*h+1))^m ≤ (2*(L+2))^m*h^(m+3) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hh (by omega : m ≤ m+3)) (by positivity : 0 ≤ (2*(L+2))^m))
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have h₀ := (vol_nonneg _).trans hp
  apply (mul_le_mul_of_nonneg_left (hv.trans (mul_le_mul hp he (by positivity) h₀)) hw).trans_eq
  unfold tubeCost rankCost h
  ring

/-- The remaining estimate concerns the far field of one pole. The scalar
multiplier and the near field have already been accounted for. -/
def FarPoles (p B L : ℝ) : Prop :=
  ∀ τ : ℝ, 0 < τ → τ ≤ 1/2 → PoleEstimate hK (region_measurable hK L τ) p B τ
    (simpleGap (levels τ)) (simpleCost (levels τ))

theorem exterior_of_far (hm : 1 ≤ m) (hf : volume (tube K 1) ≠ ⊤) (hp : vol (tube K 1) ≤ p)
    (hl : 0 ≤ L) (hb : 0 ≤ B) (h : FarPoles hK p B L) :
    ExteriorApprox hK (1400000*B+tubeCost m L) p := by
  refine exterior_layers hK ((vol_nonneg _).trans hp) hb ?_
  intro τ ht ht'
  exact ⟨region K L τ,region_measurable hK L τ,h τ ht ht',tube_near hK hm hf hp ht ht' hl⟩

theorem core_of_far (hS : MeasurableSet S) (hk : K ⊆ S) (hvol : volume S ≠ ⊤)
    (hg : 0 < γ) (hg' : γ ≤ 1) (hm : 1 ≤ m) (hf : volume (tube K 1) ≠ ⊤)
    (hp : vol (tube K 1) ≤ p) (hl : 0 ≤ L) (hb : 0 ≤ B) (h : FarPoles hK p B L)
    (Z : Set (E m)) :
    CoreApprox hS (hS.diff hK) Z γ (((1400000*B+tubeCost m L)*rankIntegral m γ)*p) :=
  of_exterior hS hK hk hvol hg hg' (exterior_of_far hK hm hf hp hl hb h) Z

end DrumProof.Grid.Frequency
