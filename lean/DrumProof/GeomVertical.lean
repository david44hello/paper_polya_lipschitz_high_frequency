-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.GeomData
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

namespace Geom
open Rough
open scoped symmDiff
variable {m d : ℕ} {U : Set (E d)} {e : E d} {f : Frame e} {C R a k L : ℝ}

variable {μ : Measure (E d)} {n : E d → E d} {p v : E d}

/-- The directional variation on lines, bounded by the full perimeter
on open sets. The oscillation bound uses Lebesgue representatives at
almost every pair of positions on a line. -/
structure Lines (U : Set (E d)) {e : E d} (f : Frame e) (μ : Measure (E d))
    (σ : E (d-1) → Measure ℝ) : Prop where
  jump : ∀ᵐ x : ℝ, ∀ᵐ t : ℝ, ∀ᵐ y,
    y ∈ sectionAt U f x ∆ sectionAt U f t →
      ∀ I : Set ℝ, IsOpen I → Convex ℝ I → x ∈ I → t ∈ I → 1 ≤ (σ y).real I
  upper (A : Set (E (d-1))) (I : Set ℝ) (O : Set (E d))
    (ha : IsOpen A) (hi : IsOpen I) (ho : IsOpen O)
    (h : ∀ y ∈ A, ∀ t ∈ I, f.point (t,y) ∈ O) :
    IntegrableOn (fun y => (σ y).real I) A ∧ (∫ y in A, (σ y).real I) ≤ μ.real O

def Vertical (U : Set (E d)) {e : E d} (f : Frame e) (μ : Measure (E d)) (x : ℝ) :=
  ∀ᵐ t : ℝ, ∀ (A : Set (E (d-1))) (I : Set ℝ) (O : Set (E d)),
    IsOpen A → volume A ≠ ⊤ → IsOpen I → Convex ℝ I → x ∈ I → t ∈ I → IsOpen O →
    (∀ y ∈ A, ∀ r ∈ I, f.point (r,y) ∈ O) →
    vol (A ∩ (sectionAt U f x ∆ sectionAt U f t)) ≤ μ.real O

def window (e : E d) (R s : ℝ) := {z | ‖z‖ ≤ R ∧ |⟪z,e⟫_ℝ| ≤ s}
def innerWindow (e : E d) (R s : ℝ) := {z | ‖z‖ < R ∧ |⟪z,e⟫_ℝ| < s}

/-- Compact-set upper bound for weak convergence of the dilated
perimeter to plane measure at a reduced boundary point. -/
def PlaneLimit (μ : Measure (E d)) (p v : E d) :=
  ∃ α : Measure (E d), IsLocallyFiniteMeasure α ∧
    (∀ e : E d, ‖e‖ = 1 → proj e v ≠ 0 → α {z | ⟪z,e⟫_ℝ = 0} = 0) ∧
    ∀ A : Set (E d), IsCompact A → ∀ a : ℝ, α.real A < a →
      ∀ᶠ k : ℝ in atTop, scaledMass μ p k A < a

/-- The geometric inputs for an open set of finite perimeter. The
normal can be extended by a unit vector off the reduced boundary. -/
structure Surface (U : Set (E d)) (C : ℝ) (μ : Measure (E d)) (n : E d → E d) : Prop where
  normal : Measurable n
  unit (x) : ‖n x‖ = 1
  tangent : ∀ᵐ p ∂μ, Tangent U p (n p) ∧ PlaneLimit μ p (n p)
  coarea (e : E d) (he : ‖e‖ = 1) (f : Frame e) :
    ∃ ν, Slices U f C ν ∧ Coarea f he ν μ n
  lines (e : E d) (_he : ‖e‖ = 1) (f : Frame e) : ∃ σ, Lines U f μ σ

def SurfaceFacts (d : ℕ) (C : ℝ) :=
  ∀ U : Set (E d), Drum U → FinitePerimeter U →
    ∃ (μ : Measure (E d)) (n : E d → E d), IsFiniteMeasure μ ∧ Surface U C μ n

end Geom

end DrumProof.Grid.Frequency
