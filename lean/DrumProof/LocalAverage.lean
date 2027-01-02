-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.LocalWindow
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

namespace Local

/-- Integrating over the window centers counts each point with the volume of one ball. -/
theorem cut_average (m : ℕ) [NeZero m] (u : RealSpace m) {R : ℝ} (hr : 0 < R) :
    Integrable (fun x => ‖cut x R u‖^2) ∧
    (∫ x, ‖cut x R u‖^2) = vol (ball (0 : E m) R) * ‖u‖^2 := by
  have hB : Drum (ball (0 : E m) R) :=
    ⟨isOpen_ball,nonempty_ball.mpr hr,measure_ball_lt_top.ne⟩
  let w := (ball (0 : E m) R).indicator (1 : E m → ℝ)
  have hw : Integrable w :=
    (integrableOn_const hB.2.2).integrable_indicator hB.1.measurableSet
  have hw' : (∫ z, w z) = vol (ball (0 : E m) R) :=
    integral_indicator_one hB.1.measurableSet
  let F := fun p : E m × E m => w (p.1 - p.2) * u p.2 ^ 2
  have hi : Integrable F (volume.prod volume) :=
    (measurePreserving_sub_prod volume volume).integrable_comp_of_integrable
      (hw.mul_prod (Lp.memLp u).integrable_sq)
  have hcut (x : E m) : ‖cut x R u‖^2 = ∫ y, F (x,y) := by
    rw [cut,Flat.mask_weight,← integral_indicator measurableSet_ball]
    apply integral_congr_ae
    filter_upwards with y
    have h : x - y ∈ ball (0 : E m) R ↔ y ∈ ball x R := by
      rw [mem_ball_zero_iff,mem_ball,dist_comm,dist_eq_norm]
    by_cases hy : y ∈ ball x R <;> simp [F,w,h,hy]
  simp_rw [hcut]
  refine ⟨hi.integral_prod_left,?_⟩
  rw [← integral_prod F hi,integral_prod_symm F hi]
  simp_rw [F,integral_mul_const,integral_sub_right_eq_self w]
  rw [integral_const_mul,hw',Translation.integral_norm_sq]

/-- The same averaging identity holds for the mass in any fixed measurable set. -/
theorem cut_mass_average {m : ℕ} [NeZero m] {D : Set (E m)} (hD : MeasurableSet D)
    (u : RealSpace m) {R : ℝ} (hr : 0 < R) :
    Integrable (fun x => massOn hD (cut x R u)) ∧
    (∫ x, massOn hD (cut x R u)) = vol (ball (0 : E m) R) * massOn hD u := by
  have comm (x : E m) : mask hD (cut x R u) = cut x R (mask hD u) := by
    have hB : MeasurableSet (ball x R) := measurableSet_ball
    unfold cut
    apply Lp.ext
    filter_upwards [mask_ae hD (mask hB u),mask_ae hB (mask hD u),
      mask_ae hD u,mask_ae hB u] with y h₁ h₂ h₃ h₄
    rw [h₁,h₂]
    by_cases hy : y ∈ D <;> by_cases hb : y ∈ ball x R <;> simp [hy,hb,h₃,h₄]
  simp_rw [massOn,comm]
  exact cut_average m (mask hD u) hr

end Local

end DrumProof.Grid.Frequency
