-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.BarrierForm
public import DrumProof.MetricPrice
public import DrumProof.RepairCost
public import DrumProof.WallShiftIndex
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

open Barrier Module Phase

variable {m : ℕ} {D K : Set (E m)} {hD : MeasurableSet D} {hK : MeasurableSet K}
    {σ : Measure (E m)} {u p c t : ℝ}

/-- Spectral hypotheses on the fixed enlarged section. Only the density
on its discarded part and the approximations at small scales are used. -/
structure WallData (hD : MeasurableSet D) (hK : MeasurableSet K) (σ : Measure (E m))
    (u p c t : ℝ) where
  R : sectionSpace hD →ₗ[ℝ] sectionSpace hD
  symm : R.IsSymmetric
  pos : ∀ v, 0 ≤ ⟪R v,v⟫_ℝ
  contract : ∀ v, ‖R v‖ ≤ ‖v‖
  form : ∀ v ∈ core hD, barrierForm σ v ≤ ‖R v‖^2
  trace : TraceLE R u
  density : let J := sectionExtend hD (hD.diff hK) sdiff_subset
    ∀ n (v : Fin n → sectionSpace (hD.diff hK)),
      (∀ a : Fin n → ℝ, ‖(∑ i, a i • v i)‖^2 ≤ ∑ i, (a i)^2) →
      ∑ i, ⟪R (J (v i)),J (v i)⟫_ℝ ≤ c
  approx : ∀ s : ℝ, 0 < s → s ≤ t →
    ∃ B, Accuracy (rawOperator hD) R B (m+3) p s

/-- Data on the ambient space shared by all fine representatives in
the same slab. The trace and rank budgets are independent of their number. -/
structure SlabMetric (hD : MeasurableSet D) (hK : MeasurableSet K) (σ : Measure (E m))
    (u r c t : ℝ) where
  T : FourierSpace m →ₗ[ℝ] FourierSpace m
  [finite : FiniteDimensional ℝ (LinearMap.range (T-hemisphere m))]
  cap : Cap T
  lower : ∀ x, (t^2/1000)*⟪hemisphere m x,x⟫_ℝ ≤ ⟪T x,x⟫_ℝ
  outside : ∀ x, (sectionMetric hD).Q x = 0 → ⟪T x,x⟫_ℝ ≤ ⟪hemisphere m x,x⟫_ℝ
  compare : WallComparison hD T σ t
  discard : DiscardBound hD hK T t c
  price : sectionPrice T hD ≤ u
  rank : (finrank ℝ (LinearMap.range (T-hemisphere m)) : ℝ) ≤ r

attribute [instance] SlabMetric.finite

/-- Construct the metric at a common scale. No ambient operator or
finite pencils are part of the spectral input. -/
theorem slab_metric (m : ℕ) [NeZero m] :
    ∃ C : ℝ, 0 < C ∧ ∀ {D K : Set (E m)} {hD : MeasurableSet D} {hK : MeasurableSet K}
      {σ : Measure (E m)} [IsFiniteMeasure σ] {u p c t : ℝ},
      0 < t → t ≤ 1/250 → 0 ≤ p → volume D ≠ ⊤ → volume (tube D 1) ≠ ⊤ →
      vol (tube D 1) ≤ p → WallData hD hK σ u p c t →
      Nonempty (SlabMetric hD hK σ (u+C*t*logCost (m+3) t*p) (C*logCost (m+3) t*p) c t) := by
  obtain ⟨C₁,hC₁,htrace⟩ := accurate_trace (m+3)
  obtain ⟨C₂,hC₂,hindex⟩ := wallShiftIndex m
  refine ⟨C₁+3*C₂+12,by positivity,?_⟩
  intro D K hD hK σ _ u p c t ht ht' hp hf htube hvol w
  have ht₁ : t ≤ 1 := by linarith
  obtain ⟨n,hn,hi⟩ := hindex hD hf htube ht ht₁ (barrierForm σ) (fun v _ => barrier_le σ v)
  obtain ⟨B,⟨hs,hfin,hr,he⟩,htr⟩ := htrace hp ht ht₁ (rawOperator hD) w.R w.approx
  have hB : TraceLE B (u + C₁*p*t^8*logCost (m+3) t) := by
    intro ι _ e ho
    have h := (le_abs_self _).trans (htr ho)
    simp only [LinearMap.sub_apply,inner_sub_left,Finset.sum_sub_distrib] at h
    linarith only [h,w.trace ho]
  let q := sectionMetric hD
  let _ : FiniteDimensional ℝ (LinearMap.range (q.cut q.free-B)) := hfin
  obtain ⟨T,hT,hl,hout,hform,htf,hrk,he',hcost⟩ :=
    repair_cost q B w.R hs w.pos w.contract ht ht' he (barrier_quad hD hf σ) hi w.form hB
  let _ : FiniteDimensional ℝ (LinearMap.range (T-hemisphere m)) := htf
  have h₀ : 0 ≤ logCost (m+3) t := zero_le_one.trans (logCost_ge_one _ _)
  have h₁ := hn.trans (mul_le_mul_of_nonneg_left hvol (by positivity))
  have h₂ : (finrank ℝ (LinearMap.range (q.cut q.free-B)) : ℝ) ≤
      p*logCost (m+3) t := hr
  have hp' := price_of_finite T hT.symm hD hf _ hcost
  refine ⟨⟨T,hT,hl,hout,wallComparison_iff.mpr hform,
    discard_of_density hD hK c t w.R he' w.density w.pos w.symm,?_,?_⟩⟩
  · have h₃ : t^8 ≤ t := pow_le_of_le_one ht.le ht₁ (by decide)
    refine hp'.trans ?_
    linarith only [mul_le_mul_of_nonneg_left h₃ (show 0 ≤ C₁*p*logCost (m+3) t by positivity),
      mul_le_mul_of_nonneg_left h₁ ht.le,mul_le_mul_of_nonneg_left h₂ ht.le,
      show 0 ≤ C₂*t*logCost (m+3) t*p by positivity,
      show 0 ≤ t*logCost (m+3) t*p by positivity]
  have hi' := Nat.cast_le (α := ℝ) |>.mpr hrk
  push_cast at hi'
  change (finrank ℝ (LinearMap.range (T-q.free)) : ℝ) ≤ _
  linarith only [hi',h₁,h₂,show 0 ≤ C₁*logCost (m+3) t*p by positivity]

end DrumProof.Grid.Frequency
