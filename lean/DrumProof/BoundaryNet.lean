-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.InnerLayers
public import DrumProof.LayerPacking
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set Metric

set_option autoImplicit false

/-- A point missing from the slightly larger ball provides a separating
functional. Its maximum on a small closed ball gives an exterior center. -/
private theorem inner_frontier_outer_ball {m : ℕ} {K : Set (E m)}
    (ho : IsOpen K) (hc : Convex ℝ K) {w : ℝ} (hw : 0 < w)
    {y : E m} (hy : y ∈ frontier (innerLayer K (w/2))) :
    ∃ z, ball z (w/8) ⊆ ball y w \ K := by
  have hmiss : ¬ ball y (3*w/5) ⊆ K := by
    intro h
    apply hy.2
    rw [(innerLayer_open K _).interior_eq]
    exact ⟨3*w/5,by linarith only [hw],h⟩
  obtain ⟨x,hx,hxK⟩ := Set.not_subset.mp hmiss
  obtain ⟨f,hf⟩ := geometric_hahn_banach_open_point hc ho hxK
  obtain ⟨z,hz,hmax⟩ := (isCompact_closedBall x (w/8)).exists_isMaxOn
    (nonempty_closedBall.mpr (by positivity)) f.continuous.continuousOn
  have hsub : ball z (w/8) ⊆ ball y w := by
    apply ball_subset_ball'
    linarith only [hw,mem_ball.mp hx,mem_closedBall.mp hz,dist_triangle z x y]
  refine ⟨z,fun u hu => ⟨hsub hu,?_⟩⟩
  intro huK
  have hmem : x + (z-u) ∈ closedBall x (w/8) := by
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,← dist_eq_norm,dist_comm]
    exact (mem_ball.mp hu).le
  have hle : f (x + (z-u)) ≤ f z := hmax hmem
  rw [map_add,map_sub] at hle
  linarith only [hle,hf u huK]

/-- A separated cover of the inner frontier with an interior and an
exterior ball in each neighborhood. -/
theorem boundary_net {m : ℕ} (hm : 1 ≤ m) {K : Set (E m)} (ho : IsOpen K)
    (hb : Bornology.IsBounded K) (hc : Convex ℝ K) {w : ℝ} (hw : 0 < w) :
    ∃ (n : ℕ) (y : Fin n → E m), (Pairwise fun i j => 3*w < dist (y i) (y j)) ∧
      (∀ i, ball (y i) (w/2) ⊆ K) ∧ (∀ i, ∃ z, ball z (w/8) ⊆ ball (y i) w \ K) ∧
      (∀ x ∈ frontier (innerLayer K (w/2)), ∃ i, x ∈ closedBall (y i) (3*w)) := by
  let D := frontier (innerLayer K (w/2))
  have hin : ∀ y ∈ D, ball y (w/2) ⊆ K := by
    intro y hy u hu
    obtain ⟨v,⟨r,hr,hv⟩,hd⟩ := Metric.mem_closure_iff.mp (frontier_subset_closure hy)
      (w/2-dist u y) (sub_pos.mpr (mem_ball.mp hu))
    apply hv
    exact mem_ball.mpr ((dist_triangle u y v).trans_lt (by linarith only [hd,hr]))
  let S := {n : ℕ | ∃ y : Fin n → E m, Spaced D (3*w) y}
  have hn : S.Nonempty := ⟨0,Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  have hbound : BddAbove S := by
    refine ⟨⌊vol K/(packVolume m*w^m)⌋₊,?_⟩
    rintro n ⟨y,hy⟩
    have hp := mul_pos (pack_pos m) (pow_pos hw m)
    have hs : Spaced D w y :=
      ⟨hy.1,fun _ _ hij => (show w < 3*w by linarith only [hw]).trans (hy.2 hij)⟩
    exact Nat.le_floor ((le_div_iff₀ hp).mpr (pack_bound hm hw hb.measure_lt_top.ne hin hs))
  let n := sSup S
  obtain ⟨y,hy⟩ := Nat.sSup_mem hn hbound
  refine ⟨n,y,hy.2,fun i => hin _ (hy.1 i),fun i =>
    inner_frontier_outer_ball ho hc hw (hy.1 i),?_⟩
  intro x hx
  by_contra! hno
  have he (i) : 3*w < dist x (y i) := lt_of_not_ge (hno i)
  have hsucc : n+1 ∈ S := by
    refine ⟨Fin.cons x y,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using hx
      | succ i => simpa using hy.1 i
    intro i j hij
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (hij rfl).elim
    · simpa using he _
    · rw [dist_comm]; simpa using he _
    · simpa using hy.2 (Fin.succ_injective _ |>.ne_iff.mp hij)
  exact Nat.not_succ_le_self n (le_csSup hbound hsucc)

end DrumProof.Grid.Frequency
