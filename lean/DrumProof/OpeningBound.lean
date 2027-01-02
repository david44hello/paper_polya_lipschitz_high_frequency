-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.OpeningMeasure
public import DrumProof.SurfaceLine
public import DrumProof.WallPlanes
public import DrumProof.SectionOpening
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

open Barrier
variable {m : ℕ} {K S : Set (E m)} {u : E m → ℝ}
    {σ : Measure (E m)} [IsFiniteMeasure σ] {ζ b R : ℝ}

theorem planes_bound {e : E m} (f : Frame e) (he : ‖e‖ = 1)
    {X : Finset ℝ} {A : ℝ → Set (E (m-1))}
    (hs : ∀ x ∈ X, MeasurableSet (A x)) (hf : ∀ x ∈ X, volume (A x) ≠ ⊤)
    (hsep : ∀ᵐ z, ∀ i ∈ heights X A z, ∀ j ∈ heights X A z, i ≠ j → 1 ≤ |i - j|) :
    OuterBound e (planes f X A) := by
  let _ := (planes_total f hf).1
  intro S u hu R _
  let B := {ξ : E m | R < ‖ξ‖}
  have hv : Integrable (fun x => portion B u x ^ 2) (planes f X A) := by
    obtain ⟨v,hv,he⟩ := section_test (MeasurableSet.univ (α := E m))
      (show u ∈ testFunctions univ from ⟨hu.1,hu.2.1,subset_univ _⟩)
    rw [portion_congr he]
    exact (wall_portion_mem hv (outer_meas m R) _).integrable_sq
  obtain ⟨hm,hint⟩ := planes_integral f hs (portion_continuous hu (outer_meas m R)) hv
  exact hint.trans_le (portion_surface_bound f he hu (outer_meas m R) _ hsep hm)

def openingRate (m : ℕ) (R ζ : ℝ) :=
  4*|boundedCost (volume : Measure (E m)) (normal m) R| / ζ^2

/-- Only the part of each wall actually open to a trial enters the price. -/
theorem opening_bound [NeZero m] {e : E m} (he : ‖e‖ = 1) (hw : OuterBound e σ)
    (hS : MeasurableSet S) (hf : volume S ≠ ⊤) (K : Set (E m))
    (hR : 2 ≤ R) (hζ : 0 < ζ) (hc : 256 ≤ R * ζ^2) (hb : 16 ≤ b * ζ^2) :
    ∃ n : ℕ, (n : ℝ) ≤ openingRate m R ζ * (vol (S \ K) + σ.real S) ∧
      ∃ Q : sectionSpace hS →ₗ[ℝ] (Fin n → ℝ), ∀ v, Q v = 0 →
      ∀ u ∈ testFunctions S, u =ᵐ[volume] v.val →
        (∫ x, u x^2 ∂openingMeasure K S σ) ≤
          (ζ*wallControl b (openingMeasure K S σ) v)^2 := by
  let _ := opening_finite hf K σ
  have hb' : 0 ≤ b :=
    (pos_of_mul_pos_left (show 0 < b*ζ^2 by linarith) (sq_nonneg _)).le
  obtain ⟨n,hn,Q,hQ⟩ := section_opening hS hf (openingMeasure K S σ) hζ hb hR
    (fun _ hu => outer_bound he hw hS hu K hR hζ hc hb')
  refine ⟨n,?_,Q,hQ⟩
  rw [openingRate,div_mul_eq_mul_div,le_div_iff₀ (by positivity),← opening_cost hf K σ]
  exact hn.trans (by rw [← mul_assoc]; gcongr; exact le_abs_self _)

end DrumProof.Grid.Frequency
