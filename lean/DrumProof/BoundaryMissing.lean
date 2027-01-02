-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.TubeBuffer
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set Metric
open scoped symmDiff

set_option autoImplicit false

variable {m : ℕ} {S K : Set (E m)} {y : E m} {w : ℝ}

/-- Separate a missing point from the open convex section. Maximizing the
separator on a small closed ball about that point gives the new center. -/
theorem missing_point_ball (ho : IsOpen S) (hc : Convex ℝ S)
    (hmiss : ¬ ball y (w/4) ⊆ S) :
    ∃ z, ball z (w/16) ⊆ ball y (w/2) \ S := by
  obtain ⟨x,hx,hxS⟩ := Set.not_subset.mp hmiss
  have hw := pos_of_mem_ball hx
  obtain ⟨f,hf⟩ := geometric_hahn_banach_open_point hc ho hxS
  obtain ⟨z,hz,hmax⟩ := (isCompact_closedBall x (w/16)).exists_isMaxOn
    (nonempty_closedBall.mpr (by linarith)) f.continuous.continuousOn
  have hsub : ball z (w/16) ⊆ ball y (w/2) := by
    apply ball_subset_ball'
    linarith only [hw,mem_ball.mp hx,mem_closedBall.mp hz,dist_triangle z x y]
  refine ⟨z,fun u hu => ⟨hsub hu,?_⟩⟩
  intro huS
  -- The opposite displacement from x cannot increase the maximum.
  have hmem : x + (z-u) ∈ closedBall x (w/16) := by
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,← dist_eq_norm,dist_comm]
    exact (mem_ball.mp hu).le
  have hle : f (x + (z-u)) ≤ f z := hmax hmem
  rw [map_add,map_sub] at hle
  linarith only [hle,hf u huS]

/-- If the center is inside and no frontier point is within twice the
radius, the entire ball belongs to the section. -/
theorem ball_subset_of_no_near_frontier (hin : ball y (w/4) ⊆ S)
    (hfar : ¬ ∃ u ∈ frontier S, dist u y < 2*w) :
    ball y w ⊆ S := by
  intro x hx
  by_contra hxS
  have hy := hin (mem_ball_self (by linarith only [pos_of_mem_ball hx]))
  obtain ⟨u,hu,hux⟩ := mem_iUnion₂.mp (near_frontier hxS hy (mem_ball.mp hx))
  refine hfar ⟨u,hu,?_⟩
  have hux' : dist u x < w := mem_ball_comm.mp hux
  linarith only [hux',mem_ball.mp hx,dist_triangle u x y]

/-- A bad center supplies a ball in the symmetric difference, on the
anchor side for a missing point and on the section side for a deep center. -/
theorem bad_center_ball (ho : IsOpen S) (hc : Convex ℝ S)
    (hin : ball y (w/2) ⊆ K) (hout : ∃ z, ball z (w/8) ⊆ ball y w \ K)
    (hbad : ¬ (ball y (w/4) ⊆ S ∧ ∃ u ∈ frontier S, dist u y < 2*w)) :
    ∃ z, ball z (w/16) ⊆ ball y w ∩ (S ∆ K) := by
  by_cases h : ball y (w/4) ⊆ S
  · have hfull := ball_subset_of_no_near_frontier h (fun hu => hbad ⟨h,hu⟩)
    obtain ⟨z,hz⟩ := hout
    refine ⟨z,fun u hu => ?_⟩
    have hr : w/16 ≤ w/8 := by linarith only [pos_of_mem_ball hu]
    obtain ⟨hy,hK⟩ := hz (ball_subset_ball hr hu)
    exact ⟨hy,Or.inl ⟨hfull hy,hK⟩⟩
  obtain ⟨z,hz⟩ := missing_point_ball ho hc h
  refine ⟨z,fun u hu => ?_⟩
  obtain ⟨hy,hS⟩ := hz hu
  have hr : w/2 ≤ w := by linarith only [pos_of_mem_ball hy]
  exact ⟨ball_subset_ball hr hy,Or.inr ⟨hin hy,hS⟩⟩

end DrumProof.Grid.Frequency
