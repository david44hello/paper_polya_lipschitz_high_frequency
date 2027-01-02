-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.RoughCore
public import DrumProof.RoughShift
public import DrumProof.RoughSample
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

namespace Rough
open Local Flat Boundary
open Phase.Channel
open scoped symmDiff
variable {d : ℕ} [NeZero (d-1)] {b : Bump (d-1)}
    {ε γ τ c t w H ρ U V η C ℓ : ℝ}
    {F G : Set (E d)} {e : E d} {f : Frame e} {q : E (d-1)}
    {p r : ℝ → ℝ} {a l : ℝ}

/-- Total perimeter and the part where no plane passes the L¹ test.
There is no requirement on a density of the section at small scales. -/
def Typical (F : Set (E d)) {e : E d} (f : Frame e) (C R a M v : ℝ) : Prop :=
  ∃ p r : ℝ → ℝ, Integrable p ∧ Integrable r ∧ (∫ x, p x) = M ∧ (∫ x, r x) ≤ v ∧
  ∀ᵐ x, volume (sectionAt F f x) ≠ ⊤ ∧
    ∃ μ : Measure (E (d-1)), IsFiniteMeasure μ ∧ SliceBounds (sectionAt F f x) μ C ∧
      p x = μ.real univ ∧ r x = μ.real {y | ¬ regular (sectionAt F f x) R a y}

def TypicalAxes (d : ℕ) (family : Set (E d) → Set (E d) → Prop) (C : ℝ) : Prop :=
  ∀ R a δ : ℝ, 0 < R → 0 < a → 0 < δ → ∀ U S, family U S →
    ∃ k₀ : ℝ, 0 < k₀ ∧ ∀ e ∈ S, ∀ (k L : ℝ), k₀ ≤ k → 0 < L →
      ∃ f : Frame e, Typical (dilateSet k (stretch U e L)) f C R a
        (areaScale U e L k) (δ * areaScale U e L k)

/-- The list may use any shift of length at most w in the transverse space. -/
def Detect (d : ℕ) (family : Set (E d) → Set (E d) → Prop) : Prop :=
  ∀ U S, family U S → Drum U ∧ (∀ e ∈ S, ‖e‖ = 1 ∧ BddAbove (crossFluxes U e)) ∧
  ∀ w : ℝ, 0 < w → ∃ k₀ : ℝ, 0 < k₀ ∧ ∀ e ∈ S, ∀ k : ℝ, k₀ ≤ k →
    ∀ f : Frame e, ∃ q : E (d-1), ‖q‖ ≤ w ∧
      w/(2*((d-1:ℕ)+1:ℝ))*crossArea U e ≤ k * change U (k⁻¹ • f.trans q)

end Rough

end DrumProof.Grid.Frequency
