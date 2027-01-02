-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.TrialSegment
public import DrumProof.WallCoefficients
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

open Phase.Channel Module

variable {d : ℕ} {F Z : Set (E d)} {e : E d} {f : Frame e}
    {V : Submodule ℝ (E d → ℝ)} {hv : V ≤ testFunctions F}
    {γ b M J R τ δ l s r c c' : ℝ} {L : Mask.Coordinates V}
    {T : FourierSpace (d-1) →ₗ[ℝ] FourierSpace (d-1)}

/-- A uniform short-segment criterion. The interpolation error per unit
length can be fixed in advance when the transverse measures have bounded
mass. No choice of samples, ambient metric or conditions is needed yet. -/
theorem small_segment [FiniteDimensional ℝ V] (hF : IsOpen F) (hf : F ⊆ ball 0 R)
    (f : Frame e) (he : ‖e‖ = 1) (hz : BoxUnion Z) (hv : V ≤ testFunctions F)
    (L : Mask.Coordinates V) (hg : 0 ≤ γ) (hg' : γ ≤ 1/4)
    (hb : 0 ≤ b) (hm : 0 < M) (J : ℝ) {p : ℝ} (hp : 0 ≤ p) (hτ : 0 < τ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {l s t : ℝ}, t ∈ Ioo l s → s-l < δ →
      ∀ {S : Set (E (d-1))} (hS : MeasurableSet S), volume S ≠ ⊤ → sectionAt F f t ⊆ S →
      ∀ (ν : Measure (E (d-1))) [IsFiniteMeasure ν], ν.real univ ≤ p →
      ∀ (T : FourierSpace (d-1) →ₗ[ℝ] FourierSpace (d-1)) (c : ℝ),
      (∀ x y : V →ₗ[ℝ] sectionSpace hS, (∀ z, x z ∈ core hS) → (∀ z, y z ∈ core hS) →
        LimitPassage (traceFamily T ((sectionMetric hS).J.comp x))
          (traceFamily T ((sectionMetric hS).J.comp y))
          (wallAction γ b ν J (3*M) (intervalMeasure Z f l s) (s-l) x y) c) →
      TrialSegment f hv T Z γ b M J L τ l s (c + (s-l)*(debitRate d γ b * ν.real univ)) := by
  obtain ⟨δ,hδ,hs,hC⟩ := interpolation_size hv L R hb hm.le hp hτ
  obtain ⟨κ,hκ,hN⟩ := trace_nodes hF he f hv
  refine ⟨min δ κ,lt_min hδ hκ,?_⟩
  intro l s t ht hw S hS hfin hsub ν hν hp' T c hu
  have hl := ht.1.trans ht.2
  obtain ⟨hd,hk⟩ := lt_min_iff.mp hw
  obtain ⟨x,y,hx,hy,hL,hR,h₁,h₂⟩ := hN l s t ht.1 ht.2 hk S hS hsub
  have ha := hu x y hx hy
  rw [h₁,h₂] at ha
  refine interval_condition f ν hl ha ?_
  intro z
  let _ := interval_finite hz he f l s
  obtain ⟨C,hc,hB,hk'⟩ := hC z
  rw [wall_chord_integral f he hf (hv z.property) hS hfin γ b ν J (3*M)
    (intervalMeasure Z f l s) hl x y hx hy z (hL z) (hR z)]
  refine (trial_expense f he hf hz (hv z.property) hc hB hl hδ hs hd.le hg hg' hb hm J ν).trans ?_
  unfold trialAction netInterval middleBill
  linarith only [mul_le_mul_of_nonneg_left (hk' _ hp') (sub_nonneg.mpr hl.le)]

end DrumProof.Grid.Frequency
