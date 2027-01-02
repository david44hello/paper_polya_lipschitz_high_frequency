-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.SlabScale
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

open Barrier Phase.Channel Module

variable {m : ℕ} [NeZero m] {D S K : Set (E m)}
    {hD : MeasurableSet D} {hK : MeasurableSet K} {σ : Measure (E m)} [IsFiniteMeasure σ]
    {e : E m} {t η u r c M h J : ℝ} (g : SlabScale m t η)
    (q : SlabMetric hD hK σ u r c t)

theorem fine_passage (ht : 0 < t) (ht' : t ≤ 1/250) (hη : 0 < η)
    (hD' : volume D ≠ ⊤) (hk : IsOpen K) (hbk : Bornology.IsBounded K)
    (hkd : thickening η K ⊆ D) (htube : volume (tube K 1) ≠ ⊤)
    (he : ‖e‖ = 1) (houter : OuterBound e σ)
    (hS : MeasurableSet S) (ho : IsOpen S) (hf : volume S ≠ ⊤) (hks : K ⊆ S)
    (J : ℝ) (hm : 0 < M) (μ : Measure (E m)) [IsFiniteMeasure μ] (hh : 0 < h)
    {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (x y : V →ₗ[ℝ] sectionSpace hS)
    (hx : ∀ z, x z ∈ core hS) (hy : ∀ z, y z ∈ core hS) :
    LimitPassage (traceFamily q.T ((sectionMetric hS).J.comp x))
      (traceFamily q.T ((sectionMetric hS).J.comp y))
      (wallAction (t^5) g.b (openingMeasure K S σ) J (3*M) μ h x y)
      (h * (stationary m t u (vol (tube K 1)) r c + g.move * (vol (S \ K) + σ.real S) +
        potentialCost m t M * μ.real univ -
        debitRate (m+1) (t^5) g.b * (vol (S \ K) + σ.real S))) := by
  obtain ⟨θ,hθ,hg,hz,hs⟩ := g.cutoff K D hbk hkd
  have hsub := (self_subset_thickening hη K).trans hkd
  have h₁ := wall_transfer q.compare q.discard q.cap q.lower q.outside ht (by linarith)
    (by positivity) he houter hS hf hsub hks hD' ho hk htube (by positivity)
    (SlabScale.power ht ht') g.large g.positive g.tail g.penalty g.coeff
    hθ hg hz hs g.small J (show 0 ≤ 3*M by positivity) μ hh x y hx hy
  apply h₁.mono
  apply mul_le_mul_of_nonneg_left _ hh.le
  apply le_sub_iff_add_le.mpr
  have h₂ := wall_rate_bound m (u := sectionPrice q.T hD)
    (r := (finrank ℝ (LinearMap.range (q.T-hemisphere m)) : ℝ)) (t := t)
    (R := g.R) (ζ := g.ζ) (b := g.b) (c := c) (o := σ.real S) (l := μ.real univ)
    (show 0 ≤ t^5 by positivity) (show 0 < t^2/1000 by positivity)
    (vol_nonneg (tube K 1)) (vol_nonneg (S \ K)) measureReal_nonneg
    (show 0 ≤ 3*M by positivity) measureReal_nonneg
  exact h₂.trans (add_le_add (add_le_add (fixedRate_mono m (by positivity) ht.le q.price q.rank)
    le_rfl) le_rfl)

end DrumProof.Grid.Frequency
