-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.RowCore
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

variable {m : ℕ} {K : Set (E m)} {x y : E m} {r η : ℝ}

theorem near_frontier (hx : x ∉ K) (hy : y ∈ K) (hxy : dist x y < r) :
    x ∈ tube K r := by
  have hr := (dist_nonneg (x := x) (y := y)).trans_lt hxy
  have h₁ : y ∈ ball x r := mem_ball_comm.mp hxy
  have h₂ : x ∈ ball x r := mem_ball_self hr
  have hu : ball x r ⊆ closure K ∪ closure Kᶜ := by
    rw [← closure_union,union_compl_self,closure_univ]
    exact subset_univ _
  obtain ⟨z,hz,h⟩ := isPreconnected_closed_iff.mp (convex_ball x r).isPreconnected
    _ _ isClosed_closure isClosed_closure hu ⟨y,h₁,subset_closure hy⟩
    ⟨x,h₂,subset_closure (show x ∈ Kᶜ from hx)⟩
  rw [← frontier_eq_closure_inter_closure] at h
  exact mem_iUnion₂.mpr ⟨z,h,mem_ball_comm.mp hz⟩

theorem buffer_subset (K : Set (E m)) (η : ℝ) :
    thickening η K \ K ⊆ tube K η := by
  rintro x ⟨hx,hx'⟩
  obtain ⟨y,hy,hd⟩ := mem_thickening_iff.mp hx
  exact near_frontier hx' hy hd

theorem buffer_tube (K : Set (E m)) (hη : 0 < η) (hη' : η < 1) :
    tube (thickening η K) 1 ⊆ tube K 2 := by
  intro x hx
  obtain ⟨y,hy,hd⟩ := mem_iUnion₂.mp hx
  have hy' : y ∉ K := fun h => hy.2 (interior_maximal
    (Subset.rfl : thickening η K ⊆ _) isOpen_thickening (self_subset_thickening hη K h))
  have hc := (frontier_subset_closure : frontier (thickening η K) ⊆ closure _) hy
  obtain ⟨z,hz,hz'⟩ := Metric.mem_closure_iff.mp hc (1-η) (by linarith)
  obtain ⟨v,hv,hv'⟩ := mem_thickening_iff.mp hz
  have hdist : dist y v < 1 := (dist_triangle y z v).trans_lt (by linarith)
  obtain ⟨p,hp,hp'⟩ := mem_iUnion₂.mp (near_frontier hy' hv hdist)
  exact mem_iUnion₂.mpr ⟨p,hp,mem_ball.mpr ((dist_triangle x y p).trans_lt
    (by linarith only [mem_ball.mp hd,mem_ball.mp hp']))⟩

theorem near_opposite {s : Finset (Row m)} {H : ℝ} {v : E (m+1)}
    (hin : joined H s ⊆ closure (baseRegion H s))
    (hv : v ∈ tube (joined H s) r) :
    (∃ w ∈ baseRegion H s, dist v w < r) ∧ (∃ w ∈ rowVoid H s, dist v w < r) := by
  obtain ⟨z,hz,hz'⟩ := mem_iUnion₂.mp hv
  have h₁ : z ∈ closure (baseRegion H s) :=
    closure_minimal hin isClosed_closure (frontier_subset_closure hz)
  have h₂ : z ∈ closure (rowVoid H s) := by
    have ho : IsOpen (joined H s) := isClosed_closure.isOpen_compl
    have h : z ∉ joined H s := fun h => hz.2 (ho.interior_eq.symm ▸ h)
    exact not_not.mp h
  have hm {T : Set (E (m+1))} (h : z ∈ closure T) : ∃ w ∈ T, dist v w < r := by
    obtain ⟨w,hw,hd⟩ := Metric.mem_closure_iff.mp h (r-dist v z) (sub_pos.mpr (mem_ball.mp hz'))
    exact ⟨w,hw,(dist_triangle v z w).trans_lt (by linarith)⟩
  exact ⟨hm h₁,hm h₂⟩

end DrumProof.Grid.Frequency
