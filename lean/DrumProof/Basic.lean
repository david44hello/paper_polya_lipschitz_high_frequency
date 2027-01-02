-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.Geometry
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology

variable {d : ℕ} {U : Set (E d)}

theorem vol_nonneg (U : Set (E d)) : 0 ≤ vol U := ENNReal.toReal_nonneg

theorem Drum.vol_pos (h : Drum U) : 0 < vol U :=
  ENNReal.toReal_pos (h.1.measure_pos volume h.2.1).ne' h.2.2

theorem weyl_pos (d : ℕ) : 0 < weyl d := by
  unfold weyl
  have hd : Drum (Metric.ball (0 : E d) 1) :=
    ⟨Metric.isOpen_ball, Metric.nonempty_ball.mpr one_pos, measure_ball_lt_top.ne⟩
  exact div_pos hd.vol_pos (pow_pos (by positivity) _)

theorem Body.drum (h : Body U) : Drum U := ⟨h.1,h.2.1,h.2.2.1.measure_lt_top.ne⟩

theorem Body.inradius_pos (hd : 1 ≤ d) (h : Body U) : 0 < inradius U := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨x,hx⟩ := h.2.1
  obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp h.1 x hx
  refine hr.trans_le (le_csSup ?_ ⟨hr.le,x,hb⟩)
  refine ⟨Metric.diam U, ?_⟩
  rintro s ⟨hs,y,hys⟩
  have hle := Metric.diam_mono hys h.2.2.1
  rw [Metric.diam_ball_eq y hs] at hle
  linarith

theorem vol_le_diam_cube {U : Set (E 3)} (h : Body U) :
    vol U ≤ Metric.diam U ^ 3 * (Real.pi * 4 / 3) := by
  obtain ⟨x,hx⟩ := h.2.1
  have hsub : U ⊆ Metric.closedBall x (Metric.diam U) :=
    fun _ hy => Metric.dist_le_diam_of_mem h.2.2.1 hy hx
  have hm := ENNReal.toReal_mono (measure_closedBall_lt_top.ne) (measure_mono
    (μ := volume) hsub)
  rw [EuclideanSpace.volume_closedBall_fin_three, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal Metric.diam_nonneg, ENNReal.toReal_ofReal (by positivity)] at hm
  exact hm

theorem unitBall_drum (d : ℕ) : Drum (Metric.ball (0 : E d) 1) :=
  ⟨Metric.isOpen_ball, Metric.nonempty_ball.mpr one_pos, measure_ball_lt_top.ne⟩

theorem unitBall_body (d : ℕ) : Body (Metric.ball (0 : E d) 1) :=
  ⟨Metric.isOpen_ball, Metric.nonempty_ball.mpr one_pos, Metric.isBounded_ball,
    convex_ball _ _⟩

theorem unitBall_radius (hd : 1 ≤ d) : inradius (Metric.ball (0 : E d) 1) = 1 := by
  let : NeZero d := ⟨by omega⟩
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt
    ⟨1, zero_le_one, 0, Set.Subset.rfl⟩ ?_ ?_
  · rintro s ⟨hs,y,hys⟩
    have hle := Metric.diam_mono hys Metric.isBounded_ball
    rw [Metric.diam_ball_eq y hs, Metric.diam_ball_eq _ zero_le_one] at hle
    linarith
  · intro b hb
    exact ⟨1, ⟨zero_le_one, 0, Set.Subset.rfl⟩, hb⟩

theorem vol_positive_example : 0 < vol (Metric.ball (0 : E 3) 1) :=
  (unitBall_drum 3).vol_pos

/-- The spectral facts needed to go from closed counts to individual ranks. -/
def SpectralOrder (d : ℕ) : Prop :=
  ∀ U : Set (E d), Drum U → Monotone (eigenvalue U) ∧ Tendsto (eigenvalue U) atTop atTop

theorem rank_le_count (h : Drum U) (hs : SpectralOrder d) {j : ℕ} (hj : 1 ≤ j)
    {w : ℝ} (hw : eigenvalue U (j-1) ≤ w) : j ≤ count U w := by
  obtain ⟨hm, ht⟩ := hs U h
  obtain ⟨N,hN⟩ := (ht.eventually_gt_atTop w).exists_forall_of_atTop
  have hf : {n | eigenvalue U n ≤ w}.Finite := by
    refine (finite_Iio N).subset ?_
    intro n hn
    exact lt_of_not_ge fun hh => (hN n hh).not_ge hn
  rw [count, ite_eq_right h.2.1.ne_empty]
  exact Set.le_ncard_of_inj_on_range id (fun i hi => (hm (show i ≤ j-1 by omega)).trans hw)
    (fun _ _ _ _ hij => hij) hf

end DrumProof
