-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.LocalWindow
public import DrumProof.LocalStrict
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

namespace Local
variable {m : ℕ} {E₀ C : Set (E m)}

/-- The two error terms together cost at most an eighth of the energy allowance,
apart from the contribution of z. -/
private theorem angle_error {a t δ G z w : ℝ} {u : RealSpace m}
    (ht : 0 < t) (ha2 : 4*a^2 ≤ t/16) (hd2 : 16*δ^2/a^2 ≤ t/16)
    (hu : ‖u‖^2 ≤ G^2) (hw : w ≤ 4*δ^2*G^2 + 4*z) :
    4*a^2*‖u‖^2 + (4/a^2)*w ≤ t/8*G^2 + (16/a^2)*z := by
  calc
    _ ≤ t/16*G^2 + (4/a^2)*(4*δ^2*G^2 + 4*z) := by gcongr
    _ = t/16*G^2 + (16*δ^2/a^2)*G^2 + (16/a^2)*z := by ring
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hd2 (sq_nonneg G)]

/-- Use the strict gain on E₀ to pay for the weighted mass on C. -/
theorem strict_gain (hE : MeasurableSet E₀) (hC : MeasurableSet C)
    (u v : RealSpace m) (h : ⟪u,v⟫_ℝ = 0) {a c t δ G z : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1) (_hc : 0 ≤ c) (ht : 0 < t) (hd : 0 < δ)
    (ha2 : 4*a^2 ≤ t/16) (hd2 : 16*δ^2/a^2 ≤ t/16)
    (hu : ‖u‖^2 ≤ G^2) (hz : 0 ≤ z)
    (he : massOn hE (u-v) ≤ 2*δ^2*G^2 + 2*z)
    (hp : c*massOn hC u ≤ t/8*G^2 + a*massOn hE u) :
    massOn hE u + c*massOn hC u ≤ ‖v‖^2 + t/4*G^2 + (16/a^2)*z := by
  have hw : massOn hE (u-v) ≤ 4*δ^2*G^2 + 4*z := by
    linarith only [he,hz,show 0 ≤ δ^2*G^2 by positivity]
  linarith only [strict hE u v h ha ha',hp,angle_error ht ha2 hd2 hu hw]

/-- On disjoint regions the errors for opposite signs share one energy allowance. -/
theorem strip_gain (hE : MeasurableSet E₀) (hC : MeasurableSet C) (hEC : Disjoint E₀ C)
    (u v : RealSpace m) {a t δ G z : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1) (ht : 0 < t) (_hd : 0 < δ)
    (ha2 : 4*a^2 ≤ t/16) (hd2 : 16*δ^2/a^2 ≤ t/16)
    (hu : ‖u‖^2 ≤ G^2) (_hz : 0 ≤ z)
    (he : massOn hE (u-v) ≤ 2*δ^2*G^2 + 2*z)
    (he' : massOn hC (u+v) ≤ 2*δ^2*G^2 + 2*z) :
    massOn hE u + massOn hC u ≤ ‖v‖^2 + t/4*G^2 + (16/a^2)*z := by
  have hw : massOn hE (u-v) + massOn hC (u+v) ≤ 4*δ^2*G^2 + 4*z := by
    linarith only [he,he']
  linarith only [two_sides hE hC hEC u v ha ha',angle_error ht ha2 hd2 hu hw,
    mul_nonneg ht.le (sq_nonneg G)]

end Local

end DrumProof.Grid.Frequency
