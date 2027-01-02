-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.WindowCore
public import DrumProof.GridIntegral
public import DrumProof.SliceVolume
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

open Frequency

variable {d : ℕ} {F : Set (E d)} {e : E d} {f : Frame e} {H t : ℝ}
    {y : E (d-1)}

/-- Thicken the union of majority cubes. Every point outside the thickening
has a whole unit ball on which the majority label is absent. -/
def majorityWindow (F : Set (E d)) {e : E d} (f : Frame e) (H t : ℝ) :=
  ⋃ w ∈ {w | (t,w) ∈ marked F f H (1/2)}, ball w 1

theorem majority_open : IsOpen (majorityWindow F f H t) :=
  isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball

theorem majority_in {j : Index d} (hj : t ∈ active F f H (1/2) j) :
    cube H j ⊆ majorityWindow F f H t := by
  intro y hy
  refine mem_iUnion₂.mpr ⟨y,?_,mem_ball_self zero_lt_one⟩
  exact mem_iUnion.mpr ⟨j,hj,hy⟩

private theorem minority_witness (hh : 0 < H) (hy : y ∉ majorityWindow F f H t) :
    ∃ w ∈ ball y 1, ∃ j : Index d, w ∈ cube H j ∧ t ∉ active F f H (1/2) j := by
  obtain ⟨w,hw,j,hj⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (measure_ball_pos (μ := volume) y zero_lt_one).ne' (ae_restrict_of_ae (cube_ae d hh))
  refine ⟨w,hw,j,hj,fun ht => hy (mem_iUnion₂.mpr ⟨w,?_,?_⟩)⟩
  · exact mem_iUnion.mpr ⟨j,ht,hj⟩
  · rwa [mem_ball,dist_comm,← mem_ball]

private theorem majority_witness (hy : y ∈ majorityWindow F f H t) :
    ∃ w ∈ ball y 1, ∃ j : Index d, w ∈ cube H j ∧ t ∈ active F f H (1/2) j := by
  obtain ⟨w,hw,hd⟩ := mem_iUnion₂.mp hy
  obtain ⟨j,hj,hc⟩ := mem_iUnion.mp (show (t,w) ∈ marked F f H (1/2) from hw)
  exact ⟨w,mem_ball.mpr ((dist_comm _ _).trans_lt (mem_ball.mp hd)),j,hc,hj⟩

theorem majority_near (hy : y ∈ majorityWindow F f H t ∪ tube (majorityWindow F f H t) 1) :
    ∃ w : E (d-1), dist y w < 4 ∧ ∃ j : Index d, w ∈ cube H j ∧ t ∈ active F f H (1/2) j := by
  rcases hy with hy|hy
  · obtain ⟨w,hw,h⟩ := majority_witness hy
    exact ⟨w,by linarith only [dist_comm y w,mem_ball.mp hw],h⟩
  obtain ⟨z,hz,hz'⟩ := mem_iUnion₂.mp hy
  obtain ⟨x,hx,hd⟩ := Metric.mem_closure_iff.mp hz.1 1 zero_lt_one
  obtain ⟨w,hw,h⟩ := majority_witness hx
  refine ⟨w,?_,h⟩
  linarith only [dist_triangle y z w,dist_triangle z x w,mem_ball.mp hz',hd,
    dist_comm x w,mem_ball.mp hw]

theorem minority_near (hh : 0 < H)
    (hy : y ∈ (majorityWindow F f H t)ᶜ ∪ tube (majorityWindow F f H t) 1) :
    ∃ w : E (d-1), dist y w < 4 ∧ ∃ j : Index d, w ∈ cube H j ∧ t ∉ active F f H (1/2) j := by
  rcases hy with hy|hy
  · obtain ⟨w,hw,h⟩ := minority_witness hh hy
    exact ⟨w,by linarith only [dist_comm y w,mem_ball.mp hw],h⟩
  obtain ⟨z,hz,hz'⟩ := mem_iUnion₂.mp hy
  have hn : z ∉ majorityWindow F f H t := by
    have hu : IsOpen (majorityWindow F f H t) := majority_open
    exact fun h => hz.2 (hu.interior_eq.symm ▸ h)
  obtain ⟨w,hw,h⟩ := minority_witness hh hn
  exact ⟨w,by linarith only [dist_triangle y z w,mem_ball.mp hz',dist_comm z w,mem_ball.mp hw],h⟩

end DrumProof.Grid
