-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.RoughSelected
public import DrumProof.RoughFine
public import DrumProof.RoughAverage
public import DrumProof.RoughExhaust
public import DrumProof.RoughShift
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

namespace Rough
open Local Flat Boundary
open Phase.Channel
open scoped symmDiff
variable {d : ℕ} [NeZero (d-1)] {b : Bump (d-1)}
    {ε γ τ c t w H ρ U V η C ℓ : ℝ}
    {F G : Set (E d)} {e : E d} {f : Frame e} {q : E (d-1)}
    {p r : ℝ → ℝ} {a l : ℝ}

omit [NeZero (d-1)] in
theorem switch_fee {n : ℕ} (hmin : 16 ≤ b.gain*ℓ) (he : 0 < ε) (hl : ℓ ≤ l-a) :
    4*ε*n ≤ (l-a)*(ε*b.gain/4*n) := by
  have hh := hmin.trans (mul_le_mul_of_nonneg_left hl b.gain_pos.le)
  linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ ε*n by positivity)]

theorem Plan.cell (h : Plan b w ε γ τ c t H ρ U V η) (hη : 0 < η)
    (hC : 0 < C) (hprice : Price (d-1) t γ U V η C)
    (hF : Drum F) (he : ‖e‖ = 1) (hq : ‖q‖ ≤ w)
    (hℓ : 0 < ℓ) (hmin : 16 ≤ b.gain*ℓ)
    (hs : ∀ᵐ x, Sample (sectionAt F f x) w H ρ (p x) (r x))
    (hG : IsOpen G) (hb : Bornology.IsBounded G) (hsub : G ⊆ F)
    (hal : a < l) (hlo : ℓ ≤ l-a) (hhi : l-a ≤ 2*ℓ)
    {X : Submodule ℝ (E d → ℝ)} [FiniteDimensional ℝ X] (hx : X ≤ testFunctions G)
    (L : Mask.Coordinates X) {z : ℝ} (hz : 0 < z) (J : ℝ) :
    let A := gainRate (d-1) ε b.gain w
    let B := lossRate (d-1) ε w
    let u := fun x => base (d-1) B C η (vol (sectionAt F f x)) (p x) (r x)
    let v := fun x => credit A B (change (sectionAt F f x) q) (r x)
    Integrable u → Integrable v → Integrable (axialWindow F f (2*ℓ)) →
    TrialSegment f hx (hemisphere (d-1)) ∅ γ (1/4) 1 J L z a l
      (∫ x in Ioc a l, u x + B/ℓ * axialWindow F f (2*ℓ) x - v x) := by
  intro A B u v hu hv hi
  have hB : 0 < B := loss_pos (d-1) h.tune.eps (by linarith only [h.width])
  obtain ⟨x,_,hsx,he'⟩ := average f hF he hal hlo hhi hℓ hB.le hu hv hi hs
  obtain ⟨n,y,hy,hl⟩ := h.selected hη hC hprice hsx hq
  obtain ⟨hint,hfee⟩ := he' (ε*b.gain/4*n)
  have hstep : TrialSegment f hx (priceMap b y ε) ∅ γ (1/4) 1 J L z a l
      (∫ t in Ioc a l, u t+B*vol (sectionAt F f t ∆ sectionAt F f x)-v x-ε*b.gain/4*n) := by
    apply fine hG hb f he hx L hz h.tune.kinetic h.tune.quarter J hal hint
    filter_upwards [hs] with y' hy'
    obtain ⟨S,hS,hf,hg,K,hk,hpass⟩ :=
      hl hy' (Slice.open_section hG f y') (fun _ h₀ => hsub h₀)
    refine ⟨S,hS,hf,hg,K,hk,?_⟩
    intro δ hδ X Y h₁ h₂
    have h' := hpass J hδ X Y h₁ h₂
    rw [Nat.sub_add_cancel (by have := NeZero.ne (d-1); omega : 1 ≤ d)] at h'
    exact h'
  have h₁ := Boundary.switch hstep hy h.tune.eps h.tune.small
  rw [Fintype.card_fin] at h₁
  exact h₁.mono ((add_le_add le_rfl (switch_fee hmin h.tune.eps hlo)).trans hfee)

end Rough

end DrumProof.Grid.Frequency
