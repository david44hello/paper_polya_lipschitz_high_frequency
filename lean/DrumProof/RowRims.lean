-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.RowCore
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

set_option autoImplicit false

variable {n : ℕ} {H r : ℝ} {s : Finset (Row n)}

private theorem rim_embedding (n : ℕ) :
    MeasurableEmbedding (firstFrame n).point := by
  have he : Topology.IsClosedEmbedding (firstFrame n).point :=
    ((firstFrame n).join (firstAxis_norm n)).isometry.isClosedEmbedding.comp
      (WithLp.homeomorphProd 2 ℝ (E n)).symm.isClosedEmbedding
  exact he.measurableEmbedding

theorem rims_measurable (H : ℝ) (s : Finset (Row n)) (r : ℝ) :
    MeasurableSet (rims H s r) := by
  apply s.measurableSet_biUnion
  intro p _
  apply (rim_embedding n).measurableSet_image'
  exact (measurableSet_ball.union measurableSet_ball).prod
    (cube_open (d := n+1) H (fun i => p.1 i.succ)).measurableSet

private theorem rim_volume_prod (H : ℝ) (p : Row n) (r : ℝ) :
    volume ((firstFrame n).point ''
      ((ball (sInf p.2) r ∪ ball (sSup p.2) r) ×ˢ baseCube H p)) =
    volume (ball (sInf p.2) r ∪ ball (sSup p.2) r) * volume (baseCube H p) := by
  have hem := rim_embedding n
  rw [← ((firstFrame n).measure_preserving (firstAxis_norm n)).measure_preimage_emb hem,
    hem.injective.preimage_image, Measure.volume_eq_prod, Measure.prod_prod]

theorem rims_finite (H : ℝ) (s : Finset (Row n)) (r : ℝ) :
    volume (rims H s r) ≠ ⊤ := by
  apply measure_biUnion_ne_top s.finite_toSet
  intro p _
  rw [rim_volume_prod]
  exact ENNReal.mul_ne_top (measure_union_ne_top measure_ball_lt_top.ne measure_ball_lt_top.ne)
    (cube_finite (d := n+1) H (fun i => p.1 i.succ))

/-- Each row contributes at most two intervals of length `2*r` over its base cube. -/
theorem rims_vol_le (s : Finset (Row n)) (hH : 0 < H) (hr : 0 < r) :
    vol (rims H s r) ≤ 4*r*boxCost H s := by
  change volume.real (rims H s r) ≤ _
  unfold rims
  refine (measureReal_biUnion_finset_le (μ := volume) s _).trans ?_
  calc
    _ ≤ ∑ _p ∈ s, 4*r*H^n := by
      refine Finset.sum_le_sum fun p _ => ?_
      rw [Measure.real, rim_volume_prod, ENNReal.toReal_mul]
      change volume.real (ball (sInf p.2) r ∪ ball (sSup p.2) r) * vol (baseCube H p) ≤ _
      have hc : vol (baseCube H p) = H^n := cube_vol (d := n+1) hH (fun i => p.1 i.succ)
      rw [hc]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hH.le n)
      refine (measureReal_union_le _ _).trans ?_
      rw [Real.volume_real_ball hr.le, Real.volume_real_ball hr.le]
      linarith
    _ = 4*r*boxCost H s := by rw [Finset.sum_const, nsmul_eq_mul, boxCost]; ring

/-- A change of membership along one fibre puts the first point within
`r` of an endpoint of a row containing the inside point. -/
theorem rim_near (hs : separatedRows s) {z : E n} {x y : ℝ} (hxy : |x-y| < r)
    (h : ((firstFrame n).point (x,z) ∈ baseRegion H s ∧
          (firstFrame n).point (y,z) ∉ baseRegion H s) ∨
         ((firstFrame n).point (y,z) ∈ baseRegion H s ∧
          (firstFrame n).point (x,z) ∉ baseRegion H s)) :
    (firstFrame n).point (x,z) ∈ rims H s r := by
  have hrow : ∃ p ∈ s, z ∈ baseCube H p ∧
      ((x ∈ p.2 ∧ y ∉ p.2) ∨ (y ∈ p.2 ∧ x ∉ p.2)) := by
    rcases h with ⟨hx,hy⟩ | ⟨hy,hx⟩
    · obtain ⟨p,hp,hxp,hz⟩ := in_region.mp hx
      exact ⟨p,hp,hz,Or.inl ⟨hxp,fun h' => hy (in_region.mpr ⟨p,hp,h',hz⟩)⟩⟩
    · obtain ⟨p,hp,hyp,hz⟩ := in_region.mp hy
      exact ⟨p,hp,hz,Or.inr ⟨hyp,fun h' => hx (in_region.mpr ⟨p,hp,h',hz⟩)⟩⟩
  obtain ⟨p,hp,hz,hcross⟩ := hrow
  refine mem_iUnion₂.mpr ⟨p,hp,(x,z),⟨?_,hz⟩,rfl⟩
  rw [(hs.1 p hp).1] at hcross
  simp only [mem_Ioo, not_and_or, not_lt] at hcross
  rw [abs_lt] at hxy
  change x ∈ ball (sInf p.2) r ∪ ball (sSup p.2) r
  simp only [mem_union, mem_ball, Real.dist_eq, abs_lt]
  rcases hcross with ⟨⟨ha,hb⟩,hc | hc⟩ | ⟨⟨ha,hb⟩,hc | hc⟩
  · left; constructor <;> linarith
  · right; constructor <;> linarith
  · left; constructor <;> linarith
  · right; constructor <;> linarith

end DrumProof.Grid.Frequency
