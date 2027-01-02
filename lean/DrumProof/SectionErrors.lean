-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.InterpolationSupport
public import DrumProof.ChordBounds
public import DrumProof.SlopeBounds
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

variable {d : ℕ} {F : Set (E d)} {e : E d} {u : E d → ℝ}
    {C R δ l s t z : ℝ} (f : Frame e)

def TrialBounds (u : E d → ℝ) (C : ℝ) :=
  ∀ x y : E d, |u x| ≤ C ∧ ‖fderiv ℝ u x‖ ≤ C ∧ |u x-u y| ≤ C*dist x y ∧
    ‖fderiv ℝ u x-fderiv ℝ u y‖ ≤ C*dist x y

def massRate (m : ℕ) (C R : ℝ) := C^2 * vol (ball (0 : E m) R)

theorem massRate_nonneg (m : ℕ) (C R : ℝ) : 0 ≤ massRate m C R :=
  mul_nonneg (sq_nonneg _) (vol_nonneg _)

theorem path_support (he : ‖e‖ = 1) (hf : F ⊆ ball 0 R) (hu : u ∈ testFunctions F)
    (l s t : ℝ) :
    pathValue f u l s t ∈ testFunctions (ball 0 R) ∧
    pathSlope f u l s ∈ testFunctions (ball 0 R) := by
  let T := testFunctions (ball (0 : E (d-1)) R)
  have hl := slice_support f he hf hu l
  have hr := slice_support f he hf hu s
  exact ⟨T.add_mem (T.smul_mem _ hl) (T.smul_mem _ hr),T.smul_mem _ (T.sub_mem hr hl)⟩

theorem section_rates (he : ‖e‖ = 1) (hf : F ⊆ ball 0 R) (hu : u ∈ testFunctions F)
    (hb : TrialBounds u C) (t : ℝ) :
    let A := massRate (d-1) C R
    mass (sectionFn f u t) ≤ A ∧ energy (sectionFn f u t) ≤ (d-1:ℕ) * A ∧
      mass (sectionFn f (along e u) t) ≤ A := by
  have hx := slice_support f he hf hu t
  have h := section_bounds f he hu hb t
  exact ⟨local_mass_bound hx (fun y => (h y).1),local_energy_bound hx (fun i y => (h y).2.2 i),
    local_mass_bound (slice_support f he hf (along_test e hu) t) (fun y => (h y).2.1)⟩

/-- An arbitrary pair of heights in the cell is allowed when comparing
the low-frequency potential with its average over the cell. -/
theorem path_cross_mass (he : ‖e‖ = 1) (hf : F ⊆ ball 0 R) (hu : u ∈ testFunctions F)
    (hc : 0 ≤ C) (hb : TrialBounds u C) (hl : l < s) (ht : t ∈ Icc l s)
    (hz : z ∈ Icc l s) (hd : s-l ≤ δ) :
    mass (pathValue f u l s t - sectionFn f u z) ≤ δ^2 * massRate (d-1) C R := by
  have h := (testFunctions _).sub_mem (path_support f he hf hu l s t).1
    (slice_support f he hf hu z)
  apply (local_mass_bound h (cross_chord f he hc (fun x y => (hb x y).2.2.1) hl ht hz hd)).trans_eq
  unfold massRate
  ring

theorem path_errors (he : ‖e‖ = 1) (hf : F ⊆ ball 0 R) (hu : u ∈ testFunctions F)
    (hc : 0 ≤ C) (hb : TrialBounds u C) (hl : l < s) (ht : t ∈ Icc l s) (hd : s-l ≤ δ) :
    let A := massRate (d-1) C R
    mass (pathValue f u l s t - sectionFn f u t) ≤ δ^2*A ∧
    energy (pathValue f u l s t - sectionFn f u t) ≤ (d-1:ℕ) * (δ^2*A) ∧
    mass (pathSlope f u l s - sectionFn f (along e u) t) ≤ δ^2*A := by
  obtain ⟨hp,hq⟩ := path_support f he hf hu l s t
  have hv := (testFunctions _).sub_mem hp (slice_support f he hf hu t)
  have hw := (testFunctions _).sub_mem hq (slice_support f he hf (along_test e hu) t)
  have hh := chord_bounds f he hu hc hb hl ht hd
  refine ⟨path_cross_mass f he hf hu hc hb hl ht ht hd,?_,?_⟩
  · apply (local_energy_bound hv (fun i y => (hh y).2 i)).trans_eq
    unfold massRate
    ring
  apply (local_mass_bound hw (slope_bounds f he hu hc hb hl ht hd)).trans_eq
  unfold massRate
  ring

end DrumProof.Grid.Frequency
