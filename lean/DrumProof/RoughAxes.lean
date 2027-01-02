-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.RoughPay
public import DrumProof.RoughError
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
/-- Only the slice approximation and a detectable direction remain.
The slope of the gain grows linearly in w relative to the penalty. -/
theorem packets {family : Set (E d) → Set (E d) → Prop} (hd : 2 ≤ d)
    (hdet : Detect d family) (hc : 0 < C) (htyp : TypicalAxes d family C) :
    SeparatedPackets d family := by
  let _ : NeZero (d-1) := ⟨by omega⟩
  obtain ⟨b⟩ := bump_exists (d-1)
  let ℓ := max 1 (16/b.gain)
  have hℓ : 1 ≤ ℓ := le_max_left _ _
  have hl := zero_lt_one.trans_le hℓ
  have hmin : 16 ≤ b.gain*ℓ := (div_le_iff₀' b.gain_pos).mp (le_max_right _ _)
  obtain ⟨A,B,hA,hB,hcost⟩ := rates (m := d-1) b.gain_pos hl
  refine ⟨A,B,32,hA,hB,by norm_num,?_⟩
  intro w hw
  have hw' : 0 < w := by linarith
  obtain ⟨ε,he,hprep⟩ := prepare b hw
  obtain ⟨ha,hb⟩ := hcost hw' he
  refine ⟨ε,he,?_⟩
  intro tol htol F S hFS
  obtain ⟨hF,hunit,haxis⟩ := hdet F S hFS
  obtain ⟨k₁,hk₁,hs₁⟩ := haxis w hw'
  obtain ⟨P,hP,hsamp⟩ := typical_sample (d := d) hc
  let η := π*tol/(4*P)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨γ,τ,c,t,H,ρ,U,V,h⟩ := hprep η hη
  obtain ⟨D,hD,hprice⟩ := h.rate
  have hpay : 0 < fee (d-1) (gainRate (d-1) ε b.gain w) (lossRate (d-1) ε w) D := by
    have hg₁ := gain_pos (d-1) he b.gain_pos hw'
    have hg₂ := loss_pos (d-1) he hw'
    have := weyl_pos (d-1+1)
    unfold fee
    positivity
  obtain ⟨R,a,δ,hR,h₀,hδ,hs⟩ := hsamp hw h.radius h.margin (mul_pos pi_pos htol) hpay
  obtain ⟨k₂,hk₂,hs₂⟩ := htyp R a δ hR h₀ hδ F S hFS
  refine ⟨max k₁ k₂,hk₁.trans_le (le_max_left _ _),?_⟩
  intro e hes L hL k hk n ht
  obtain ⟨he',hflux⟩ := hunit e hes
  obtain ⟨hk',hk''⟩ := max_le_iff.mp hk
  have hk₀ := hk₁.trans_le hk'
  obtain ⟨f,hf⟩ := hs₂ e hes k L hk'' hL
  obtain ⟨q,hq,hx⟩ := hs₁ e hes k hk' f
  have hm : 0 ≤ areaScale F e L k :=
    mul_nonneg (by positivity) (cross_nonneg hflux)
  obtain ⟨p,r,hp,hr,hs',hy⟩ := hs ((stretched_drum hF he' hL).dilate hk₀).1 hm hf
  exact h.pay hη hD hprice hd hF he' hk₀ hL hℓ hmin ha hb hq hx hp hr hs' hy ht

end Rough

end DrumProof.Grid.Frequency
