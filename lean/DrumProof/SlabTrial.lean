-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.SlabFine
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

open Barrier Phase.Channel Module

variable {d : ℕ} [NeZero (d-1)] {F Z : Set (E d)} {e : E d}
    {D K : Set (E (d-1))} {hD : MeasurableSet D} {hK : MeasurableSet K}
    {σ : Measure (E (d-1))} [IsFiniteMeasure σ] {w : E (d-1)}
    {V : Submodule ℝ (E d → ℝ)} [FiniteDimensional ℝ V]
    {t η u r c M J l s τ : ℝ} (g : SlabScale (d-1) t η)
    (q : SlabMetric hD hK σ u r c t)

def opened (F : Set (E d)) (f : Frame e) (K : Set (E (d-1))) (σ : Measure (E (d-1))) (x : ℝ) :=
  let S := K ∪ sectionAt F f x
  vol (S \ K) + σ.real S

def slabPrice (Z : Set (E d)) (f : Frame e) (M t a A : ℝ) (v : ℝ → ℝ) (l s : ℝ) :=
  (s-l)*a + A*(∫ x in Ioc l s, v x) + potentialCost (d-1) t M * volumePrice Z f l s

omit [NeZero (d-1)] in
theorem slabPrice_add (hz : BoxUnion Z) (he : ‖e‖ = 1) (f : Frame e)
    {a A k : ℝ} {v : ℝ → ℝ} (hl : l ≤ k) (hs : k ≤ s) (hi : IntegrableOn v (Ioc l s)) :
    slabPrice Z f M t a A v l k + slabPrice Z f M t a A v k s =
      slabPrice Z f M t a A v l s := by
  have hu := Ioc_union_Ioc_eq_Ioc hl hs
  have hv : (∫ x in Ioc l k, v x) + (∫ x in Ioc k s, v x) = ∫ x in Ioc l s, v x := by
    have hd : Disjoint (Ioc l k) (Ioc k s) :=
      disjoint_left.mpr fun _ hx hy => hy.1.not_ge hx.2
    rw [← hu,setIntegral_union hd measurableSet_Ioc
      (hi.mono_set (Ioc_subset_Ioc_right hs)) (hi.mono_set (Ioc_subset_Ioc_left hl))]
  unfold slabPrice
  rw [volumePrice_add hz he f hl hs,← hv]
  ring

/-- Fine cuts use one ambient metric. Their number and the chosen
representatives do not enter the cost. -/
theorem slab_trial
    (ht : 0 < t) (ht' : t ≤ 1/250) (hη : 0 < η)
    (hD' : volume D ≠ ⊤) (hk : IsOpen K) (hbk : Bornology.IsBounded K)
    (hkd : thickening η K ⊆ D) (htube : volume (tube K 1) ≠ ⊤)
    (hw : ‖w‖ = 1) (houter : OuterBound w σ)
    (hF : IsOpen F) (hb : Bornology.IsBounded F) (f : Frame e) (he : ‖e‖ = 1)
    (hz : BoxUnion Z) (hm : 0 < M) (J : ℝ) (hv : V ≤ testFunctions F)
    (L : Mask.Coordinates V) (hτ : 0 < τ) (hl : l < s) :
    TrialSegment f hv q.T Z (t^5) g.b M J L τ l s
      (slabPrice Z f M t (stationary (d-1) t u (vol (tube K 1)) r c) g.move
        (opened F f K σ) l s) := by
  have hd : d-1+1 = d := by have := NeZero.ne (d-1); omega
  obtain ⟨R,hR⟩ := hb.subset_ball 0
  let v := opened F f K σ
  obtain ⟨hi,hp⟩ := section_opening_integrable hF hb he f hk σ l s
  have hi' : IntegrableOn v (Ioc l s) := hi
  have hp' : 0 ≤ vol (ball (0 : E (d-1)) R) + σ.real univ :=
    add_nonneg (vol_nonneg _) measureReal_nonneg
  obtain ⟨δ,hδ,hsm⟩ := small_segment hF hR f he hz hv L (by positivity)
    (SlabScale.power ht ht') g.bpos.le hm J hp' hτ
  let a := stationary (d-1) t u (vol (tube K 1)) r c
  refine small_cells hl hδ (fun x y => TrialSegment f hv q.T Z (t^5) g.b M J L τ x y
    (slabPrice Z f M t a g.move v x y)) ?_ ?_
  · intro x y hx hy hy' hxy
    obtain ⟨z,hz',hs⟩ := sample_inside hy (hi'.mono_set (Ioc_subset_Ioc hx hy'))
    let S := K ∪ sectionAt F f z
    have ho : IsOpen S := hk.union (Slice.open_section hF f z)
    have hf : volume S ≠ ⊤ := section_union_finite hb he f hbk.measure_lt_top.ne z
    let ν := openingMeasure K S σ
    let μ := intervalMeasure Z f x y
    let _ : IsFiniteMeasure ν := opening_finite hf K σ
    let _ : IsFiniteMeasure μ := interval_finite hz he f x y
    have hv' : ν.real univ = v z := opening_cost hf K σ
    have h₁ := hsm hz' hxy ho.measurableSet hf subset_union_right ν
      (hv'.le.trans (hp R hR z)) q.T _ (fun X Y hX hY =>
        fine_passage g q ht ht' hη hD' hk hbk hkd htube hw houter ho.measurableSet ho hf
          subset_union_left J hm μ (sub_pos.mpr hy) X Y hX hY)
    refine h₁.mono ?_
    rw [hv',hd]
    change (y-x)*(a + g.move*v z + potentialCost (d-1) t M * μ.real univ -
      debitRate d (t^5) g.b * v z) + _ ≤ _
    unfold slabPrice volumePrice
    unfold μ
    linarith only [mul_le_mul_of_nonneg_left hs (g.move_nonneg ht)]
  intro x y z hx hy hz' hzs h₁ h₂
  rw [← slabPrice_add hz he f hy.le hz'.le (hi'.mono_set (Ioc_subset_Ioc hx hzs))]
  exact h₁.trans h₂ he hz hy.le hz'.le

end DrumProof.Grid.Frequency
