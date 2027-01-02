-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.LocalPlane

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Metric
open scoped ENNReal InnerProductSpace

set_option autoImplicit false

namespace Local

/-- The plane estimate holds for tests supported within half the margin of the open set. -/
theorem Tests.near_plane {m : ℕ} {ι : Type} {δ t a c w M R H : ℝ} (d : Tests m δ ι)
    (ha : 0 < a) (ha' : a ≤ 1) (hc : 0 ≤ c) (ht : 0 < t) (hd : 0 < δ)
    (ha2 : 4*a^2 ≤ t/16) (hd2 : 16*δ^2/a^2 ≤ t/16)
    (hM : 0 < M) (hH : R+M+d.L+1 ≤ H)
    {S D : Set (E m)} (hS : IsOpen S) (hD : MeasurableSet D)
    {x : E m} (hp : Flat.Plane S H (d.ρ/2) x)
    {T : Set (E m)} (htest : MeasurableSet T) (hf : volume T ≠ ⊤)
    (hnear : ∀ p ∈ T, ∃ z ∈ S, dist p z < d.ρ/2)
    {u : sectionSpace htest} (hu : u ∈ core htest)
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
    refine quiet_mask (hi htest hf u hu g hg).1 hE ?_ x R
    intro y hy p hpt hpy
    obtain ⟨q,hqs,hpq⟩ := hnear p hpt
    have hyH : y ∈ ball x H :=
      ball_subset_ball (show R+M ≤ H by linarith only [d.size,hH]) hy.2
    have hqH : q ∈ ball x H := by
      apply mem_ball.mpr
      linarith only [dist_triangle q p x,dist_comm q p,dist_triangle p y x,
        hpq,hpy,mem_ball.mp hy.2,d.small,hH]
    have hqy : ⟪q-y,v⟫_ℝ ≤ d.ρ/2 := by
      rw [← sub_sub_sub_cancel_right q y x,inner_sub_left]
      exact (sub_le_sub ((hplane q hqH).1 hqs) ((hplane y hyH).2 hy.1)).trans_eq
        (sub_sub_cancel _ _)
    have hproj := real_inner_le_norm (p-q) v
    rw [hv,mul_one,← dist_eq_norm] at hproj
    rw [← sub_add_sub_cancel p q y,inner_add_left]
    exact (add_le_add (hproj.trans hpq.le) hqy).trans_eq (add_halves _)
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
