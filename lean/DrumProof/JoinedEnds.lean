-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.RowCore
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

set_option autoImplicit false

variable {n : ℕ} {H : ℝ} {s : Finset (Row n)} {k : ℤ} {p q : Row n} {z : E n}

theorem leftWalls_finite (H : ℝ) (s : Finset (Row n)) : IsFiniteMeasure (leftWalls H s) := by
  constructor
  rw [leftWalls, sum_apply]
  refine (ENNReal.sum_ne_top.mpr ?_).lt_top
  intro p _
  let _ := leftFace_finite H p
  exact measure_ne_top _ _

/-- A common transverse point and slab determine the full cube index.
Distinct rows there have ordered, possibly touching, open intervals. -/
private theorem row_interval_order (hH : 0 < H) (hs : separatedRows s)
    (hk : ∀ p ∈ s, p.1 0 = k) (hp : p ∈ s) (hq : q ∈ s) (hne : p ≠ q)
    (hzp : z ∈ baseCube H p) (hzq : z ∈ baseCube H q) :
    sSup p.2 ≤ sInf q.2 ∨ sSup q.2 ≤ sInf p.2 := by
  have htail : (fun i : Fin n => p.1 i.succ) = (fun i => q.1 i.succ) := by
    by_contra h
    exact Set.disjoint_left.mp (cube_disjoint (d := n+1) hH h) hzp hzq
  have hi : p.1 = q.1 := by
    funext i
    cases i using Fin.cases with
    | zero => exact (hk p hp).trans (hk q hq).symm
    | succ j => exact congrFun htail j
  have hd := hs.2 p hp q hq hi hne
  rw [(hs.1 p hp).1, (hs.1 q hq).1, Set.Ioo_disjoint_Ioo, min_le_iff,
    le_max_iff, le_max_iff] at hd
  rcases hd with (h | h) | (h | h)
  · linarith only [h, (hs.1 p hp).2]
  · exact Or.inl h
  · exact Or.inr h
  · linarith only [h, (hs.1 q hq).2]

theorem leftEndpoints_separated (hH : 0 < H) (hs : separatedRows s)
    (hk : ∀ p ∈ s, p.1 0 = k) (hp : p ∈ s) (hq : q ∈ s) (hne : p ≠ q)
    (hzp : z ∈ baseCube H p) (hzq : z ∈ baseCube H q) :
    1 ≤ |sInf p.2 - sInf q.2| := by
  rcases row_interval_order hH hs hk hp hq hne hzp hzq with h | h
  · exact le_trans (by linarith only [h, (hs.1 p hp).2]) (neg_le_abs _)
  · exact le_trans (by linarith only [h, (hs.1 q hq).2]) (le_abs_self _)

theorem leftEndpoint_mem_rowVoid (hH : 0 < H) (hs : separatedRows s)
    (hk : ∀ p ∈ s, p.1 0 = k) (hp : p ∈ s) (hzp : z ∈ baseCube H p) :
    (firstFrame n).point (sInf p.2,z) ∈ rowVoid H s := by
  refine ⟨_, z, rfl, ⟨fun i => p.1 i.succ, hzp⟩, ?_⟩
  intro h
  obtain ⟨q,hq,hx,hzq⟩ := in_region.mp h
  rw [(hs.1 q hq).1] at hx
  have hne : p ≠ q := by
    rintro rfl
    exact (lt_irrefl _ hx.1)
  rcases row_interval_order hH hs hk hp hq hne hzp hzq with ho | ho
  · linarith only [ho, hx.1, (hs.1 p hp).2]
  · exact (not_lt_of_ge ho) hx.2

theorem leftWalls_real_joined (hH : 0 < H) (hs : separatedRows s)
    (hk : ∀ p ∈ s, p.1 0 = k) : (leftWalls H s).real (joined H s) = 0 := by
  have hj : MeasurableSet (joined H s) := isClosed_closure.isOpen_compl.measurableSet
  suffices hzero : leftWalls H s (joined H s) = 0 by
    rw [Measure.real, hzero, ENNReal.toReal_zero]
  rw [leftWalls, sum_apply]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hm : Measurable (fun z : E n => (firstFrame n).point (sInf p.2,z)) :=
    (firstFrame n).continuous_point.measurable.comp (measurable_const.prodMk measurable_id)
  refine (Measure.map_apply (μ := volume.restrict (baseCube H p)) hm hj).trans ?_
  rw [Measure.restrict_apply (hj.preimage hm)]
  have hd : Disjoint ((fun z : E n => (firstFrame n).point (sInf p.2,z)) ⁻¹' joined H s)
      (baseCube H p) := by
    refine Set.disjoint_left.mpr fun z hz hzp => ?_
    exact hz (subset_closure (leftEndpoint_mem_rowVoid hH hs hk hp hzp))
  rw [Set.disjoint_iff_inter_eq_empty.mp hd, measure_empty]

end DrumProof.Grid.Frequency
