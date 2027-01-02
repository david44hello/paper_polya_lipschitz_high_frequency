-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.OpeningMeasure
public import DrumProof.WallCutMap
public import DrumProof.WallCutEnergy
public import DrumProof.WallRate
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

open Barrier Phase Phase.Channel Module

variable {m : ℕ} {D S K : Set (E m)}

    {hD : MeasurableSet D} {hS : MeasurableSet S}
    {ν σ : Measure (E m)} [IsFiniteMeasure σ] {u θ : E m → ℝ}
    {C t γ b ζ : ℝ} {v : sectionSpace hS}

open scoped ContDiff

def wallSquare (hD : MeasurableSet D) (T : FourierSpace m →ₗ[ℝ] FourierSpace m)
    (t : ℝ) (w : sectionSpace hD) :=
  ‖(sectionMetric hD).cut T w‖^2 + t/4*⟪(sectionMetric hD).cut T w,w⟫_ℝ

def WallComparison (hD : MeasurableSet D) (T : FourierSpace m →ₗ[ℝ] FourierSpace m)
    (σ : Measure (E m)) (t : ℝ) : Prop :=
  ∀ w : sectionSpace hD, ∀ u ∈ testFunctions D, u =ᵐ[volume] w.val →
    DrumProof.mass u - energy u - (∫ x, u x^2 ∂σ) ≤ wallSquare hD T t w

theorem wall_energy (hg : 0 ≤ γ) (hb : 0 ≤ b) (ν : Measure (E m))
    (hu : u ∈ testFunctions S) (he : u =ᵐ[volume] v.val) :
    wallForm γ b ν v ≤ DrumProof.mass u - energy u + γ*wallControl b ν v^2 := by
  rw [wall_eq γ b ν hu he,wall_control_sq hb,← multiplier_congr he]
  have hh : multiplier high u ≤ multiplier weight u := by
    have := spectrum_finite hu
    unfold multiplier
    rw [← spectrum_integral hu (b := high) (by unfold high; fun_prop),
      ← spectrum_integral hu (b := weight) (by unfold weight high f; fun_prop)]
    have hi := (spectrum_moment hu).1
    exact integral_mono (integrable_high hi) ((integrable_f hi).add (integrable_high hi))
      fun r => le_add_of_nonneg_left (sqrt_nonneg _)
  exact (sub_le_self _ (wall_penalty_nonneg hb _ _)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (hh.trans (le_add_of_nonneg_right (wall_penalty_nonneg hb _ _))) hg))

theorem clipped_integral (θ : E m → ℝ) (hθ : ContDiff ℝ ∞ θ)
    (hu : u ∈ testFunctions S) (σ : Measure (E m)) [IsFiniteMeasure σ] :
    (∫ x, clipped θ u x ^ 2 ∂σ) ≤ ∫ x, u x ^ 2 ∂σ := by
  have hi : MemLp u 2 σ := hu.1.continuous.memLp_of_hasCompactSupport hu.2.1
  have hj : MemLp (clipped θ u) 2 σ :=
    (hθ.cos.continuous.mul hu.1.continuous).memLp_of_hasCompactSupport hu.2.1.mul_left
  apply integral_mono hj.integrable_sq hi.integrable_sq
  intro x
  change (cos (θ x) * u x)^2 ≤ u x^2
  rw [mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (by
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (abs_cos_le_one (θ x)) 2)

theorem wall_compare {T : FourierSpace m →ₗ[ℝ] FourierSpace m}
    (hw : WallComparison hD T σ t) (hK : MeasurableSet K)
    (hθ : ContDiff ℝ ∞ θ) (ht : ∀ x, 0 ≤ θ x ∧ θ x ≤ π/2 ∧ ‖gradient θ x‖ ≤ C)
    (hz : ∀ x ∈ K, θ x = 0) (hs : tsupport (fun x => cos (θ x)) ⊆ D)
    (hg : 0 ≤ γ) (hb : 0 ≤ b) (hζ : 0 ≤ ζ)
    (hu : u ∈ testFunctions S) (he : u =ᵐ[volume] v.val) {w : sectionSpace hD}
    (hc : clipped θ u =ᵐ[volume] w.val)
    (hr : (∫ x, u x^2 ∂openingMeasure K S σ) ≤
      (ζ * wallControl b (openingMeasure K S σ) v)^2) :
    ‖(sectionMetric hD).J w - (sectionMetric hS).J v‖ ≤ ζ * wallControl b (openingMeasure K S σ) v ∧
    wallForm γ b (openingMeasure K S σ) v ≤ wallSquare hD T t w +
      (γ + (1+C^2)*ζ^2)*wallControl b (openingMeasure K S σ) v^2 := by
  rw [opening_mass hK hS hu] at hr
  have hm := (sub_le_sub_left (clipped_integral θ hθ hu σ) _).trans
    (hw w _ (clipped_test hθ hs hu) hc)
  exact smooth_wall_comparison hK hθ ht hz hs hu hζ (sqrt_nonneg _)
    (integral_nonneg fun _ => sq_nonneg _) hr (wall_energy hg hb _ hu he) hm (wall_cut_norm_sq he hc)

end DrumProof.Grid.Frequency
