-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.RowCore
import Mathlib.Tactic

set_option autoImplicit false

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

variable {n : ℕ} {H : ℝ} {s : Finset (Row n)}

/-- Group left faces at the same height. On each axial line the separation
hypothesis rules out multiplicity and separates the remaining heights. -/
theorem leftWalls_outerBound
    (hsep : ∀ z : E n, ∀ p ∈ s, ∀ q ∈ s, p ≠ q →
      z ∈ baseCube H p → z ∈ baseCube H q → 1 ≤ |sInf p.2 - sInf q.2|) :
    OuterBound (firstAxis n) (leftWalls H s) := by
  classical
  let a := fun p : Row n => sInf p.2
  let X := s.image a
  let T := fun x : ℝ => s.filter (fun p => a p = x)
  let A := fun x : ℝ => ⋃ p ∈ T x, baseCube H p
  have hm (p : Row n) : IsOpen (baseCube H p) :=
    cube_open (d := n+1) H (fun i => p.1 i.succ)
  have hd (x : ℝ) : PairwiseDisjoint (↑(T x) : Set (Row n)) (baseCube H) := by
    intro p hp q hq hpq
    obtain ⟨hp', hpx⟩ := Finset.mem_filter.mp hp
    obtain ⟨hq', hqx⟩ := Finset.mem_filter.mp hq
    refine disjoint_left.mpr fun z hzp hzq => ?_
    have h := hsep z p hp' q hq' hpq hzp hzq
    change 1 ≤ |a p - a q| at h
    norm_num [hpx, hqx] at h
  have heq : planes (firstFrame n) X A = leftWalls H s := by
    have hx (p : Row n) (hp : p ∈ s) : a p ∈ X := Finset.mem_image_of_mem a hp
    refine Eq.trans ?_ (Finset.sum_fiberwise_of_maps_to (g := a) hx (leftFace H))
    unfold planes
    refine Finset.sum_congr rfl fun x _ => ?_
    have hmap : Measurable (fun z : E n => (firstFrame n).point (x,z)) :=
      (firstFrame n).continuous_point.measurable.comp (measurable_const.prodMk measurable_id)
    have hrestrict : volume.restrict (A x) = ∑ p ∈ T x, volume.restrict (baseCube H p) :=
      (Measure.restrict_biUnion_finset (hd x) (fun p => (hm p).measurableSet)).trans
        (Measure.sum_coe_finset (T x) (fun p => volume.restrict (baseCube H p)))
    refine (Measure.mapₗ_apply_of_measurable hmap (volume.restrict (A x))).symm.trans ?_
    rw [hrestrict, map_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpx : sInf p.2 = x := (Finset.mem_filter.mp hp).2
    rw [Measure.mapₗ_apply_of_measurable hmap, leftFace, hpx]
    rfl
  rw [← heq]
  intro S u hu R hR
  refine planes_bound (firstFrame n) (firstAxis_norm n) (X := X) (A := A) ?_ ?_ ?_ hu R hR
  · intro x _
    exact (isOpen_iUnion fun p => isOpen_iUnion fun _ => hm p).measurableSet
  · intro x _
    refine ((measure_biUnion_finset_le (μ := volume) (T x) (baseCube H)).trans_lt
      (ENNReal.sum_ne_top.mpr ?_).lt_top).ne
    exact fun p _ => cube_finite (d := n+1) H (fun i => p.1 i.succ)
  filter_upwards with z
  intro i hi j hj hij
  obtain ⟨p,hp,hzp⟩ := mem_iUnion₂.mp (Finset.mem_filter.mp hi).2
  obtain ⟨q,hq,hzq⟩ := mem_iUnion₂.mp (Finset.mem_filter.mp hj).2
  obtain ⟨hp',hpi⟩ := Finset.mem_filter.mp hp
  obtain ⟨hq',hqj⟩ := Finset.mem_filter.mp hq
  have hpq : p ≠ q := fun h => hij (hpi.symm.trans ((congrArg a h).trans hqj))
  rw [← hpi, ← hqj]
  exact hsep z p hp' q hq' hpq hzp hzq

end DrumProof.Grid.Frequency
