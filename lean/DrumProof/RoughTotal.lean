-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.RoughCell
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

def fee (m : ℕ) (A B C : ℝ) := C+π*weyl (m+1)+B+(2*A+B)

/-- The cost of changes of lists is paid by the credit of the anchor.
The trial itself need only have compactly supported representatives. -/
theorem Plan.total (h : Plan b w ε γ τ c t H ρ U V η) (hη : 0 < η)
    (hC : 0 < C) (hprice : Price (d-1) t γ U V η C)
    (hF : Drum F) (he : ‖e‖ = 1) (hq : ‖q‖ ≤ w)
    (hℓ : 0 < ℓ) (hmin : 16 ≤ b.gain*ℓ)
    (hs : ∀ᵐ x, Sample (sectionAt F f x) w H ρ (p x) (r x))
    (hp : Integrable p) (hr : Integrable r) {Q : ℝ} (hQ : 0 ≤ Q)
    (hmot : ∀ x : ℝ, |x| ≤ 2*ℓ → change F (x • e) ≤ Q)
    {n : ℕ} (ht : Trial F 1 n) :
    let A := gainRate (d-1) ε b.gain w
    let B := lossRate (d-1) ε w
    π*n ≤ π*weyl d*vol F - A*change F (f.trans q) + B*4*Q +
      (η*(∫ x, p x) + fee (d-1) A B C*(∫ x, r x)) := by
  intro A B
  have hd : d-1+1 = d := Nat.sub_add_cancel (by have := NeZero.ne (d-1); omega)
  let W := π*weyl (d-1+1)
  let u := fun x => base (d-1) B C η (vol (sectionAt F f x)) (p x) (r x)
  let v := fun x => credit A B (change (sectionAt F f x) q) (r x)
  obtain ⟨hvol,hvol',_⟩ := Slice.section_volume hF he f
  obtain ⟨hshift,hshift'⟩ := shift_slices hF he f q
  obtain ⟨hwin,hwin'⟩ := osc hF he f (mul_pos two_pos hℓ) hQ hmot
  have hu : Integrable u :=
    ((hvol.const_mul W).fun_add (hp.const_mul η)).fun_add (hr.const_mul _)
  have hv : Integrable v := (hshift.const_mul A).sub' (hr.const_mul _)
  have hw := hwin.const_mul (B/ℓ)
  let J := √(2+3/γ)
  have hg := h.positive
  have hj : √2 ≤ J := sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
  have hcut : 3 ≤ γ*(J^2-1) := by
    rw [show J^2 = 2+3/γ from sq_sqrt (by positivity)]
    field_simp
    linarith
  have hi := (hu.fun_add hw).sub' hv
  have h₀ : π*n ≤ ∫ x, u x + B/ℓ*axialWindow F f (2*ℓ) x - v x := by
    apply finish hF.1 ht f he hg hj hcut hℓ hi
    intro G ho hb hsub l s hls X _ hx L z hz
    have hz' : BoxUnion (∅ : Set (E d)) := ⟨∅,by simp⟩
    refine boundary_mesh hℓ hls hi.integrableOn he hz' ?_
    intro x y _ hxy _ hlo hhi
    exact h.cell hη hC hprice hF he hq hℓ hmin hs ho hb hsub hxy hlo hhi hx L hz J hu hv hwin
  have hU : (∫ x, u x) = W*vol F + η*(∫ x, p x) + (C+W+B)*(∫ x, r x) := by
    unfold u base
    rw [integral_add ((hvol.const_mul W).fun_add (hp.const_mul η)) (hr.const_mul _),
      integral_add (hvol.const_mul W) (hp.const_mul η)]
    simp only [integral_const_mul,hvol',W]
  have hV : (∫ x, v x) = A*change F (f.trans q) - (2*A+B)*(∫ x, r x) := by
    unfold v credit
    rw [integral_sub (hshift.const_mul A) (hr.const_mul _)]
    simp only [integral_const_mul,hshift']
  rw [integral_sub (hu.fun_add hw) hv,integral_add hu hw,hU,hV,integral_const_mul] at h₀
  have hB : 0 < B := loss_pos _ h.tune.eps (by linarith only [h.width])
  have hpay := mul_le_mul_of_nonneg_left hwin' (div_pos hB hℓ).le
  rw [show B/ℓ * (2*(2*ℓ)*Q) = B*4*Q by field_simp; ring] at hpay
  unfold W at h₀
  unfold fee
  rw [hd] at h₀ ⊢
  linarith only [h₀,hpay]

end Rough

end DrumProof.Grid.Frequency
