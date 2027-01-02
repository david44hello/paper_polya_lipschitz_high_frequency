-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.LocalWindow

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Metric
open scoped InnerProductSpace

set_option autoImplicit false

namespace Local

variable {m : ℕ}

/-- Translation along the normal sends the local boundary collar outside the open set. -/
theorem collar_shift {x v : E m} {u r H R ρ w : ℝ} {S : Set (E m)}
    (hS : IsOpen S) (hv : ‖v‖ = 1) (hρ : ρ ≤ 1) (hw : 4 ≤ w) (hr : 3*w+2 ≤ r)
    (hH : R+r+3*w+2 ≤ H)
    (h : ∀ z ∈ ball x H, (z ∈ S → ⟪z-x,v⟫_ℝ ≤ u) ∧ (z ∉ S → u-ρ ≤ ⟪z-x,v⟫_ℝ))
    {z : E m} (hz : z ∈ ball x R) (hc : z ∈ tube S (3*w)) :
    z + r • v ∉ S ∧ z + r • v ∈ ball x (R+r+1) := by
  have hzx := mem_ball.mp hz
  have hd : dist (z + r • v) z = r := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg
      (show 0 ≤ r by linarith only [hw,hr]),hv,mul_one]
  have ht : dist (z + r • v) x < R+r := by
    linarith only [dist_triangle (z + r • v) z x,hd,hzx]
  refine ⟨?_,mem_ball.mpr (by linarith only [ht])⟩
  intro hs
  have hu := (h (z + r • v) (mem_ball.mpr (by linarith only [ht,hw,hH]))).1 hs
  unfold tube at hc
  obtain ⟨y,hy,hzy⟩ := mem_iUnion₂.mp hc
  rw [hS.frontier_eq] at hy
  have hyz : dist y z < 3*w := by rw [dist_comm]; exact mem_ball.mp hzy
  have hyx : y ∈ ball x H := mem_ball.mpr (by
    linarith only [dist_triangle y z x,hyz,hzx,hw,hr,hH])
  have hl := (h y hyx).2 hy.2
  have hp := real_inner_le_norm (y-z) v
  rw [hv,mul_one,← dist_eq_norm,inner_sub_left] at hp
  rw [inner_sub_left] at hl
  rw [inner_sub_left,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
    hv,one_pow,mul_one] at hu
  linarith only [hl,hu,hp,hyz,hρ,hr]

/-- A translated mask is bounded by any mask containing its translated domain. -/
theorem mask_translate_bound {D E₀ : Set (E m)} (hD : MeasurableSet D)
    (hE : MeasurableSet E₀) (z : E m) (h : ∀ y ∈ D, y+z ∈ E₀) (v : RealSpace m) :
    ‖mask hD (shiftBy (-z) v)‖ ≤ ‖mask hE v‖ := by
  rw [← (shiftBy (-z)).norm_map (mask hE v)]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [mask_ae hD (shiftBy (-z) v),shift_ae (-z) v,shift_ae (-z) (mask hE v),
    (measurePreserving_add_right volume z).quasiMeasurePreserving.ae (mask_ae hE v)]
    with y hd hv he hm
  rw [hd]
  by_cases hy : y ∈ D
  · rw [indicator_of_mem hy,hv,he,sub_neg_eq_add,hm,indicator_of_mem (h y hy)]
  rw [indicator_of_notMem hy,norm_zero]
  exact norm_nonneg _

end Local

end DrumProof.Grid.Frequency
