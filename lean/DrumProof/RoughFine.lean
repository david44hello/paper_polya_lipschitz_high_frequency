-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.BoundaryMesh
public import DrumProof.BoundarySample
public import DrumProof.SmallSegment
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Metric
open Phase.Channel

set_option autoImplicit false

namespace Rough

variable {d : ℕ} {F : Set (E d)} {e : E d}
    {V : Submodule ℝ (E d → ℝ)} [FiniteDimensional ℝ V]
    {τ γ l s : ℝ} {r : ℝ → ℝ}

/-- Sample a good section in each short cell. The debit for the sampled
opening cancels the corresponding deduction from the section rate. -/
theorem fine (hF : IsOpen F) (hb : Bornology.IsBounded F)
    (f : Frame e) (he : ‖e‖ = 1) (hv : V ≤ testFunctions F)
    (L : Mask.Coordinates V) (hτ : 0 < τ) (hg : 0 ≤ γ) (hg' : γ ≤ 1/4)
    (J : ℝ) (hl : l < s) (hi : IntegrableOn r (Ioc l s))
    (T : FourierSpace (d-1) →ₗ[ℝ] FourierSpace (d-1))
    (hp : ∀ᵐ t : ℝ, ∃ (S : Set (E (d-1))) (hS : MeasurableSet S), volume S ≠ ⊤ ∧
      sectionAt F f t ⊆ S ∧ ∃ K : Set (E (d-1)), S \ K ⊆ sectionAt F f t ∧
      ∀ {h : ℝ}, 0 < h →
      ∀ x y : V →ₗ[ℝ] sectionSpace hS, (∀ v, x v ∈ core hS) → (∀ v, y v ∈ core hS) →
        LimitPassage (traceFamily T ((sectionMetric hS).J.comp x))
          (traceFamily T ((sectionMetric hS).J.comp y))
          (wallAction γ (1/4) (volume.restrict (S \ K)) J 3 0 h x y)
          (h * (r t - debitRate d γ (1/4) * vol (S \ K)))) :
    TrialSegment f hv T ∅ γ (1/4) 1 J L τ l s (∫ t in Ioc l s, r t) := by
  obtain ⟨R,hR⟩ := hb.subset_ball 0
  have hz : BoxUnion (∅ : Set (E d)) := ⟨∅,by simp⟩
  obtain ⟨δ,hδ,hsm⟩ := small_segment hF hR f he hz hv L hg hg'
    (by norm_num : (0:ℝ) ≤ 1/4) one_pos J (vol_nonneg (ball (0 : E (d-1)) R)) hτ
  have hstep : ∀ a b, l ≤ a → a < b → b ≤ s → b-a < δ →
      TrialSegment f hv T ∅ γ (1/4) 1 J L τ a b (∫ t in Ioc a b, r t) := by
    intro a b ha hab hb' hw
    obtain ⟨t,ht,hgood,hs⟩ := sample_interval_on (hi.mono_set (Ioc_subset_Ioc ha hb')) hab hp
    obtain ⟨S,hS,hf,hsub,K,hK,hpass⟩ := hgood
    let ν := volume.restrict (S \ K)
    let _ : IsFiniteMeasure ν :=
      isFiniteMeasure_restrict.mpr (measure_ne_top_of_subset sdiff_subset hf)
    have hmass : ν.real univ = vol (S \ K) := by simp [ν,Measure.real,vol]
    have hbound : ν.real univ ≤ vol (ball (0 : E (d-1)) R) := by
      rw [hmass]
      exact measureReal_mono (hK.trans (sectionAt_subset_ball he f hR t)) measure_ball_lt_top.ne
    have hμ : intervalMeasure ∅ f a b = 0 := by simp [intervalMeasure]
    refine (hsm ht hw hS hf hsub ν hbound T
      ((b-a) * (r t - debitRate d γ (1/4) * vol (S \ K))) ?_).mono ?_
    · rw [hμ,mul_one]
      exact hpass (sub_pos.mpr hab)
    rw [hmass,mul_sub,sub_add_cancel]
    exact hs
  exact boundary_fine_mesh hδ hl hi he hz hstep

end Rough
end DrumProof.Grid.Frequency
