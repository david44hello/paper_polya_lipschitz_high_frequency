-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.CoreSpectrum
public import DrumProof.WallFiniteRank
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Module Barrier Phase
open scoped ENNReal InnerProductSpace

variable {m : ℕ} {D : Set (E m)} {hD : MeasurableSet D} {σ : Measure (E m)}

/-- The shifted form on the smooth core includes the exact surface
integral of the smooth representative, even for a singular measure. -/
def wallNorm (σ : Measure (E m)) (x : core hD) : ℝ :=
  2 * ‖x.val‖^2 - barrierForm σ x.val

theorem wallNorm_eq (σ : Measure (E m)) (x : core hD)
    {u : E m → ℝ} (hu : u ∈ testFunctions D) (he : u =ᵐ[volume] x.val.val) :
    wallNorm σ x = DrumProof.mass u + energy u + ∫ y, u y ^ 2 ∂σ := by
  have hm : DrumProof.mass u = ‖x.val‖^2 := (output_sq (u := x.val.val) he.symm).symm
  rw [wallNorm,barrier_eq σ hu he,hm]
  ring

theorem wallNorm_lower (σ : Measure (E m)) (x : core hD) : ‖x.val‖^2 ≤ wallNorm σ x := by
  obtain ⟨u,hu,he⟩ := x.property
  have hm : DrumProof.mass u = ‖x.val‖^2 := (output_sq (u := x.val.val) he.symm).symm
  have hg : 0 ≤ energy u := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [wallNorm_eq σ x hu he,hm]
  exact (le_add_of_nonneg_right hg).trans (le_add_of_nonneg_right
    (integral_nonneg fun _ => sq_nonneg _))

theorem wallNorm_free (σ : Measure (E m)) (x : core hD) :
    wallNorm 0 x ≤ wallNorm σ x := by
  obtain ⟨u,hu,he⟩ := x.property
  rw [wallNorm_eq 0 x hu he,wallNorm_eq σ x hu he,integral_zero_measure,add_zero]
  exact le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)

abbrev WallSpectrum (hD : MeasurableSet D) (σ : Measure (E m)) :=
  CoreSpectrum (core hD).subtype (wallNorm σ)

private theorem from_isometric_cores {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (U : Submodule ℝ H) (q : H → ℝ)
    (hq : QuadraticOn (fun x : U => q x.val))
    (hb : ∀ x : U, ‖x.val‖^2 ≤ 2*‖x.val‖^2 - q x.val)
    (hi : ∀ {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
      (j : X →ₗᵢ[ℝ] H), (∀ x, j x ∈ U) →
      FiniteIndexAtAllScales j.toLinearMap (fun x => 2*‖j x‖^2 - q (j x))) :
    Nonempty (CoreSpectrum U.subtype (fun x => 2*‖x.val‖^2 - q x.val)) := by
  refine CoreSpectrum.exists_of_finite_index
    (((QuadraticOn.sq_norm U.subtype).mul 2).sub hq) ?_ hb
    (hi U.subtypeₗᵢ fun x => x.property)
  intro x hx
  have hn : x.val ≠ 0 := fun h => hx (Subtype.ext h)
  exact (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hn)).trans_le (hb x)

/-- The compact form construction works on every measurable section of
finite volume, with any finite nonnegative penalty measure. -/
theorem wall_spectrum (hD : MeasurableSet D) (hf : volume D ≠ ⊤)
    (σ : Measure (E m)) [IsFiniteMeasure σ] : Nonempty (WallSpectrum hD σ) := by
  exact from_isometric_cores (core hD) (barrierForm σ)
    (barrier_quad hD hf σ) (wallNorm_lower σ)
    (fun j hj => wall_finite_rank_of_isometry hf σ j hj)

theorem wall_spectrum_bound (w : WallSpectrum hD σ)
    (x : sectionSpace hD) (hx : x ∈ core hD) :
    barrierForm σ x ≤ ∑ k, Barrier.mass (w.modes.v k) * ⟪w.e k,x⟫_ℝ^2 := by
  have h := w.bound ⟨x,hx⟩
  change 2*‖x‖^2 - (2*‖x‖^2 - barrierForm σ x) ≤ _ at h
  rw [sub_sub_cancel] at h
  exact h

/-- Min-max comparison between the penalized and free completions.
The threshold is strict on both sides, including at energy one. -/
theorem wall_spectrum_count (w : WallSpectrum hD σ) (u : WallSpectrum hD 0)
    (r : ℝ) (hr : r ≤ 1) :
    (Finset.univ.filter fun k => w.modes.v k < r).card ≤
      (Finset.univ.filter fun k => u.modes.v k < r).card :=
  w.compare u (wallNorm_free σ) hr

end DrumProof.Grid.Frequency
