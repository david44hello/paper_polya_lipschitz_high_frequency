-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.BallConditions
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Mask
open Set MeasureTheory Real

set_option autoImplicit false

/-- The tangent weight centered at the midpoint of the full window. -/
def turnWeight (ω a b t : ℝ) : ℝ :=
  ω * Real.tan (ω * (t - (a + b) / 2))

private theorem hasDerivAt_turnWeight {ω a b t : ℝ} (ho : 0 < ω) (ho' : ω < Real.pi)
    (h : b - a ≤ 1) (ht : t ∈ Icc a b) :
    HasDerivAt (turnWeight ω a b) (ω ^ 2 + turnWeight ω a b t ^ 2) t := by
  let θ := fun x : ℝ => ω * (x - (a + b) / 2)
  have hθ : θ t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    have h₁ : -(1 / 2 : ℝ) ≤ t - (a + b) / 2 := by linarith only [ht.1, h]
    have h₂ : t - (a + b) / 2 ≤ 1 / 2 := by linarith only [ht.2, h]
    constructor
    · dsimp only [θ]
      linarith only [mul_le_mul_of_nonneg_left h₁ ho.le, ho']
    · dsimp only [θ]
      linarith only [mul_le_mul_of_nonneg_left h₂ ho.le, ho']
  have hd : HasDerivAt θ ω t := by
    simpa only [θ, mul_one] using
      (((hasDerivAt_id' t).sub_const ((a + b) / 2)).const_mul ω)
  have htan := Real.hasDerivAt_tan_of_mem_Ioo hθ
  rw [one_div, ← Real.inv_one_add_tan_sq (Real.cos_pos_of_mem_Ioo hθ).ne', inv_inv] at htan
  change HasDerivAt _ (ω ^ 2 + (ω * Real.tan (θ t)) ^ 2) t
  convert ((htan.comp t hd).const_mul ω) using 1
  · rfl
  · ring

/-- Wirtinger's inequality on a subinterval, with both endpoint contributions
computed using the same weight on the enclosing window. -/
theorem window_wirtinger {ω a b l r : ℝ} {u v : ℝ → ℝ}
    (ho : 0 < ω) (ho' : ω < Real.pi) (h : b - a ≤ 1)
    (hl : a ≤ l) (hlr : l < r) (hr : r ≤ b)
    (hu : ∀ t, HasDerivAt u (v t) t) (hv : Continuous v) :
    ω ^ 2 * (∫ t in Set.Ioc l r, u t ^ 2) ≤
      (∫ t in Set.Ioc l r, v t ^ 2) + turnWeight ω a b r * u r ^ 2 -
        turnWeight ω a b l * u l ^ 2 := by
  let q := turnWeight ω a b
  have hq (t : ℝ) (ht : t ∈ uIcc l r) : HasDerivAt q (ω ^ 2 + q t ^ 2) t := by
    rw [uIcc_of_le hlr.le] at ht
    exact hasDerivAt_turnWeight ho ho' h ⟨hl.trans ht.1, ht.2.trans hr⟩
  have cq : ContinuousOn q (uIcc l r) :=
    fun t ht => (hq t ht).continuousAt.continuousWithinAt
  have cu : Continuous u := continuous_iff_continuousAt.mpr fun t => (hu t).continuousAt
  let D := fun t => (ω ^ 2 + q t ^ 2) * u t ^ 2 + q t * (2 * u t * v t)
  have hD (t : ℝ) (ht : t ∈ uIcc l r) :
      HasDerivAt (fun x => q x * u x ^ 2) (D t) t := by
    simpa [D] using (hq t ht).fun_mul ((hu t).fun_pow 2)
  have iD : IntervalIntegrable D volume l r := by
    apply ContinuousOn.intervalIntegrable
    exact ((continuousOn_const.add (cq.pow 2)).mul (cu.pow 2).continuousOn).add
      (cq.mul ((continuous_const.mul cu).mul hv).continuousOn)
  have iv : IntervalIntegrable (fun t => v t ^ 2) volume l r :=
    (hv.pow 2).intervalIntegrable l r
  have iu : IntervalIntegrable (fun t => ω ^ 2 * u t ^ 2) volume l r :=
    (continuous_const.mul (cu.pow 2)).intervalIntegrable l r
  have bound : (∫ t in l..r, ω ^ 2 * u t ^ 2) ≤ ∫ t in l..r, v t ^ 2 + D t := by
    apply intervalIntegral.integral_mono_on hlr.le iu (iv.add iD)
    intro t _
    dsimp only [D]
    nlinarith only [sq_nonneg (v t + q t * u t)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add iv iD,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hD iD,
    intervalIntegral.integral_of_le hlr.le, intervalIntegral.integral_of_le hlr.le,
    ← add_sub_assoc] at bound
  exact bound

end DrumProof.Grid.Mask
