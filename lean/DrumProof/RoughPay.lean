-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.RoughTotal
public import DrumProof.RoughScaleCost
public import DrumProof.RoughData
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
variable {A B L k tol : ℝ}

omit [NeZero (d-1)] in
theorem scaled_change (hd : 2 ≤ d) (hF : Drum F) (he : ‖e‖ = 1) (f : Frame e)
    (hk : 0 < k) (hL : 0 < L)
    (h : w/(2*((d-1:ℕ)+1:ℝ))*crossArea F e ≤ k*change F (k⁻¹ • f.trans q)) :
    w/(2*((d-1:ℕ)+1:ℝ))*areaScale F e L k ≤
      change (dilateSet k (stretch F e L)) (f.trans q) := by
  rw [shift_scale hF he f hk hL,show k^d = k^(d-1)*k by
    rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ d)],areaScale]
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ L*k^(d-1) by positivity)]

theorem Plan.pay (h : Plan b w ε γ τ c t H ρ U V η)
    (hη : 0 < η) (hC : 0 < C) (hprice : Price (d-1) t γ U V η C)
    (hd : 2 ≤ d) (hF : Drum F) (he : ‖e‖ = 1) (hk : 0 < k) (hL : 0 < L)
    (hℓ : 1 ≤ ℓ) (hmin : 16 ≤ b.gain*ℓ)
    (ha : gainRate (d-1) ε b.gain w * (w/(2*((d-1:ℕ)+1:ℝ))) = π * (A*w*(ε/w^(d-1))))
    (hb : lossRate (d-1) ε w * 4 * (2*(2*ℓ)) = π * (B*(ε/w^(d-1))))
    (hq : ‖q‖ ≤ w)
    (hx : w/(2*((d-1:ℕ)+1:ℝ))*crossArea F e ≤ k*change F (k⁻¹ • f.trans q))
    (hp : Integrable p) (hr : Integrable r)
    (hs : ∀ᵐ x, Sample (sectionAt (dilateSet k (stretch F e L)) f x) w H ρ (p x) (r x))
    (hy : η*(∫ x, p x) + fee (d-1) (gainRate (d-1) ε b.gain w)
      (lossRate (d-1) ε w) C*(∫ x, r x) ≤ π*tol*areaScale F e L k)
    {n : ℕ} (ht : Trial (stretch F e L) (k^2) n) :
    A*w*(ε/w^(d-1))*areaScale F e L k - B*(ε/w^(d-1))*modScale F e L k -
      tol*areaScale F e L k ≤ weyl d * vol (stretch F e L) * k^d - n := by
  have h₂ : 1 ≤ 2*ℓ := by linarith
  have hm := boundary_scaled_motion hF he hL hk h₂
  have hQ : 0 ≤ 2*(2*ℓ)*modScale F e L k :=
    (vol_nonneg _).trans (hm 0 (by simpa using zero_le_one.trans h₂))
  have hU := stretched_drum hF he hL
  have ht' := boundary_trial (by omega : 1 ≤ d) hU hk ht
  have h₀ := h.total hη hC hprice (hU.dilate hk) he hq (zero_lt_one.trans_le hℓ)
    hmin hs hp hr hQ hm ht'
  apply balance ha hb b.gain_pos h.tune.eps (by linarith only [h.width])
    (scaled_change hd hF he f hk hL hx) hy
  dsimp only at h₀
  rw [vol_dilateSet hk] at h₀
  linarith only [h₀]

end Rough

end DrumProof.Grid.Frequency
