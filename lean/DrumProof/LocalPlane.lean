-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.LocalTests
public import DrumProof.LocalCost
public import DrumProof.LocalAngles
public import DrumProof.LocalReach

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Metric
open scoped ENNReal InnerProductSpace

set_option autoImplicit false

namespace Local

/-- On a plane window, the gain on the enlarged exterior pays for the boundary tube. -/
theorem Tests.plane {m : ℕ} {ι : Type} {δ t a c w M R H : ℝ} (d : Tests m δ ι)
    (ha : 0 < a) (ha' : a ≤ 1) (hc : 0 ≤ c) (ht : 0 < t) (hd : 0 < δ)
    (ha2 : 4*a^2 ≤ t/16) (hd2 : 16*δ^2/a^2 ≤ t/16)
    (hM : 0 < M) (hH : R+M+d.L ≤ H)
    {S D : Set (E m)} (hS : IsOpen S) (hf : volume S ≠ ⊤) (hD : MeasurableSet D)
    {x : E m} (hp : Flat.Plane S H d.ρ x)
    {u : sectionSpace hS.measurableSet} (hu : u ∈ core hS.measurableSet)
    {g : RealSpace m} (hg : Signal u.val g)
    (hreach : ∀ v : RealSpace m, Low v →
      c * massOn ((tube_measurable S (3*w)).inter
        (show MeasurableSet (ball x R) from measurableSet_ball)) v ≤
      t/8*‖v‖^2 + a * massOn (hS.measurableSet.compl.inter
        (show MeasurableSet (ball x (R+M)) from measurableSet_ball)) v)
    {z : ℝ} (hz : 0 ≤ z) (hzB : ∀ i, cost (d.B i) R g x ≤ z) :
    massOn ((hS.measurableSet.compl.diff hD).inter
      (show MeasurableSet (ball x R) from measurableSet_ball)) (d.A (cut x R g)) +
    c * massOn (((tube_measurable S (3*w)).diff hD).inter
      (show MeasurableSet (ball x R) from measurableSet_ball)) (d.A (cut x R g)) ≤
      ‖d.N (cut x R g)‖^2 + t/4*‖cut x R g‖^2 + (16/a^2)*z := by
  obtain ⟨v,b,hv,hplane⟩ := hp
  obtain ⟨i,hi⟩ := d.sides v hv
  have hB : MeasurableSet (ball x R) := measurableSet_ball
  have hC := (tube_measurable S (3*w)).inter hB
  have hE := hS.measurableSet.compl.inter
    (show MeasurableSet (ball x (R+M)) from measurableSet_ball)
  have hzero : mask hE (cut x R (d.B i g)) = 0 := by
    refine quiet_mask (hi hS.measurableSet hf u hu g hg).1 hE ?_ x R
    intro y hy p hps hpy
    have hyH : y ∈ ball x H :=
      ball_subset_ball ((le_add_of_nonneg_right d.size.le).trans hH) hy.2
    have hpH : p ∈ ball x H := by
      apply mem_ball.mpr
      refine (dist_triangle p y x).trans_lt ((add_lt_add hpy (mem_ball.mp hy.2)).trans_le ?_)
      rw [add_comm]
      exact hH
    rw [← sub_sub_sub_cancel_right p y x,inner_sub_left]
    exact (sub_le_sub ((hplane p hpH).1 hps) ((hplane y hyH).2 hy.1)).trans_eq
      (sub_sub_cancel _ _)
  let f := cut x R g
  have hA := pow_le_pow_left₀ (norm_nonneg _) (d.na f) 2
  have he := (test_error hE (d.B i) g x R _ hzero (d.first i f)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hzB i) (by norm_num)))
  have hr := (hreach (d.A f) (d.low f)).trans
    (add_le_add (mul_le_mul_of_nonneg_left hA (by positivity)) le_rfl)
  have hgain := strict_gain hE hC _ _ (d.ortho i f) ha ha' hc ht hd ha2 hd2 hA hz he hr
  refine le_trans ?_ (hgain.trans (add_le_add (add_le_add ?_ le_rfl) le_rfl))
  · refine add_le_add (mask_sq_mono _ _ hE ?_)
      (mul_le_mul_of_nonneg_left (mask_sq_mono _ _ hC ?_) hc)
    · exact fun _ hy => ⟨hy.1.1,ball_subset_ball (le_add_of_nonneg_right hM.le) hy.2⟩
    · exact fun _ hy => ⟨hy.1.1,hy.2⟩
  · exact pow_le_pow_left₀ (norm_nonneg _) (d.bound i f) 2

end Local

end DrumProof.Grid.Frequency
