-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.LocalTests
public import DrumProof.LocalCost
public import DrumProof.LocalAngles

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

namespace Local

/-- Assign the upper margin to the first test and the remaining exterior
points to the opposite test, even when the two margins overlap. -/
theorem Tests.strip {m : ℕ} {ι : Type} {δ t a R H : ℝ} (d : Tests m δ ι)
    (ha : 0 < a) (ha' : a ≤ 1) (ht : 0 < t) (hd : 0 < δ)
    (ha2 : 4*a^2 ≤ t/16) (hd2 : 16*δ^2/a^2 ≤ t/16) (hH : R+d.L ≤ H)
    {S D : Set (E m)} (hS : IsOpen S) (hf : volume S ≠ ⊤) (hD : MeasurableSet D)
    {x : E m} (hp : Flat.Strip S H d.ρ x) {u : sectionSpace hS.measurableSet}
    (hu : u ∈ core hS.measurableSet) {g : RealSpace m} (hg : Signal u.val g)
    {z : ℝ} (hz : 0 ≤ z) (hzB : ∀ i, cost (d.B i) R g x ≤ z)
    (hzC : ∀ i, cost (d.C i) R g x ≤ z) :
    massOn ((hS.measurableSet.compl.diff hD).inter
      (show MeasurableSet (ball x R) from measurableSet_ball)) (d.A (cut x R g)) ≤
      ‖d.N (cut x R g)‖^2 + t/4*‖cut x R g‖^2 + (16/a^2)*z := by
  obtain ⟨v,l,b,hv,_,hs⟩ := hp
  obtain ⟨i,hi⟩ := d.sides v hv
  obtain ⟨hB,hC⟩ := hi hS.measurableSet hf u hu g hg
  let W := (Sᶜ \ D) ∩ ball x R
  let P := {y : E m | b-d.ρ ≤ ⟪y-x,v⟫_ℝ}
  have hW : MeasurableSet W := (hS.measurableSet.compl.diff hD).inter measurableSet_ball
  have hP : MeasurableSet P :=
    measurableSet_le measurable_const ((continuous_id.sub continuous_const).inner
      continuous_const).measurable
  have near {y q : E m} (hy : y ∈ W) (hq : q ∈ S) (h : dist q y < d.L) :
      ⟪q-x,v⟫_ℝ ∈ Icc l b := by
    apply (hs q (mem_ball.mpr ?_)).1 hq
    refine (dist_triangle q y x).trans_lt ((add_lt_add h (mem_ball.mp hy.2)).trans_le ?_)
    rwa [add_comm]
  have hb : mask (hW.inter hP) (cut x R (d.B i g)) = 0 := by
    refine quiet_mask hB _ ?_ x R
    intro y hy q hq h
    rw [← sub_sub_sub_cancel_right q y x,inner_sub_left]
    exact sub_le_comm.mpr ((sub_le_sub_right (near hy.1 hq h).2 _).trans hy.2)
  have hc : mask (hW.diff hP) (cut x R (d.C i g)) = 0 := by
    refine quiet_mask hC _ ?_ x R
    intro y hy q hq h
    have hyH := ball_subset_ball ((le_add_of_nonneg_right d.size.le).trans hH) hy.1.2
    have hlow := ((hs y hyH).2 hy.1.1.1).resolve_right hy.2
    rw [inner_neg_right,← sub_sub_sub_cancel_right q y x,inner_sub_left,neg_sub]
    exact sub_le_iff_le_add'.mpr (hlow.trans (add_le_add (near hy.1 hq h).1 le_rfl))
  refine (mask_sq_mono hW _ ((hW.inter hP).union (hW.diff hP))
    (inter_union_sdiff W P).ge).trans ((mask_union_sq (hW.inter hP) (hW.diff hP) _).trans ?_)
  refine (strip_gain (hW.inter hP) (hW.diff hP) disjoint_sdiff_inter.symm
    (d.A (cut x R g)) (d.H i (cut x R g)) ha ha' ht hd ha2 hd2
    (pow_le_pow_left₀ (norm_nonneg _) (d.na _) 2) hz ?_ ?_).trans ?_
  · exact (test_error (hW.inter hP) (d.B i) g x R _ hb (d.first i _)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hzB i) zero_le_two))
  · exact (test_error (hW.diff hP) (d.C i) g x R _ hc (d.second i _)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hzC i) zero_le_two))
  exact add_le_add (add_le_add (pow_le_pow_left₀ (norm_nonneg _) (d.bound i _) 2) le_rfl) le_rfl

end Local

end DrumProof.Grid.Frequency
