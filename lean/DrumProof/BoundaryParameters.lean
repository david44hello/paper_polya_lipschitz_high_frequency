-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.BoundarySpeed
public import DrumProof.BoundaryTube
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

open Barrier
namespace Boundary

variable {m : ℕ} {ι : Type} {ε : ℝ} {S : Set (E m)}

variable {γ a τ t c R P r w η δ κ : ℝ} {hS : MeasurableSet S} {H : Set (E m)}
    {ν : Measure (E m)} {b : Bump m}

theorem LocalBound.weaken {u : ℝ} (hH : MeasurableSet H)
    (h : LocalBound hS 0 a ν hH c t P) (ha : 0 ≤ a)
    (hg : 0 ≤ γ) (ht : t + γ ≤ u) :
    LocalBound hS γ a ν hH c u P := by
  obtain ⟨n,D,hn,hd⟩ := h
  refine ⟨n,D,hn,?_⟩
  intro v hv hz
  have hv' : multiplier high v.val ≤ wallControl a ν v ^ 2 := by
    rw [wall_control_sq ha]
    refine le_trans ?_ (le_add_of_nonneg_right (wall_penalty_nonneg ha _ _))
    obtain ⟨f₀,hf,he⟩ := hv
    rw [← multiplier_congr he,← multiplier_congr he]
    have := spectrum_finite hf
    have hj := (spectrum_moment hf).1
    unfold multiplier
    rw [← spectrum_integral hf (b := high) (by unfold high; fun_prop),
      ← spectrum_integral hf (b := weight) (by unfold weight high f; fun_prop)]
    exact integral_mono (integrable_high hj) ((integrable_f hj).add (integrable_high hj))
      (fun _ => le_add_of_nonneg_left (sqrt_nonneg _))
  have h₀ := hd v hv hz
  unfold wallForm at h₀ ⊢
  linarith only [h₀,mul_le_mul_of_nonneg_left hv' hg,
    mul_le_mul_of_nonneg_right ht (sq_nonneg (wallControl a ν v))]

/-- The required local comparison, before introducing the upper band.
The zero-coefficient case places no lower bound on section volume. -/
def UniformBound (m : ℕ) (w δ c t : ℝ) : Prop :=
  ∀ κ : ℝ, 0 < κ → ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, r₀ ≤ r →
    ∀ S : Set (E m), S ⊆ ball 0 r → ∀ ho : IsOpen S, Convex ℝ S → δ*r^m ≤ vol S →
      LocalBound ho.measurableSet 0 (1/4) 0 (tube_measurable S (3*w)) c t (κ*r^(m-1))

def Raw (m : ℕ) : Prop :=
  ∀ w : ℝ, 4 ≤ w → ∀ t : ℝ, 0 < t → UniformBound m w 0 0 t

def Gain (m : ℕ) : Prop :=
  ∀ w : ℝ, 4 ≤ w → ∀ δ θ : ℝ, 0 < δ → 0 < θ →
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ UniformBound m w δ c (θ*c)

theorem tune_packet (b : Bump m) (h : Gain m) (hw : 4 ≤ w) (hδ : 0 < δ) :
    ∃ τ c ε : ℝ, 0 < τ ∧ 0 < c ∧ 0 < ε ∧ ε ≤ 1/8 ∧ ε ≤ c*τ ∧
      96*τ ≤ b.gain/4 ∧ UniformBound m w δ c (τ*ε/2) := by
  let τ := b.gain/512
  have ht : 0 < τ := div_pos b.gain_pos (by norm_num)
  obtain ⟨c,hc,hu,hb⟩ := h w hw δ (τ^2/2) hδ (by positivity)
  refine ⟨τ,c,c*τ,ht,hc,mul_pos hc ht,?_,le_rfl,?_,?_⟩
  · exact (mul_le_of_le_one_left ht.le hu).trans (by unfold τ; linarith only [b.gain_le])
  · unfold τ
    linarith only [b.gain_pos]
  rwa [show τ*(c*τ)/2 = τ^2/2*c by ring]

variable [NeZero m]

theorem choose_error {C ζ : ℝ} (hC : 0 < C) (hζ : 0 < ζ) (hη : 0 < η) :
    ∃ t γ κ : ℝ, 0 < t ∧ t ≤ 1 ∧ 0 < γ ∧ γ ≤ ζ ∧ γ ≤ t/6 ∧ 0 < κ ∧
      ∀ p r : ℝ, 0 ≤ p → p ≤ C*r^(m-1) → 0 < r →
        errorCost m t γ p 0 (κ*r^(m-1)) (κ*r^(m-1)) ≤ η*r^(m-1) := by
  have hc := tailConstant_pos m
  obtain ⟨t,ht,h1,_,he⟩ := choose_threshold (m+3) (C := 6*tailConstant m*C)
    (show 0 < η/3 by positivity) zero_lt_one
  let γ := min ζ (min (t/6) (η/3/(8*(|bandPrice m|+1)*C)))
  have hg : 0 < γ := by unfold γ; positivity
  refine ⟨t,γ,η/54,ht,h1.le,hg,min_le_left _ _,(min_le_right _ _).trans
    (min_le_left _ _),by positivity,?_⟩
  intro p r hp hpc hr
  have h₁ : 8*γ*bandPrice m*p ≤ η/3*r^(m-1) := by
    have hu : γ ≤ η/3/(8*(|bandPrice m|+1)*C) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hv := (le_div_iff₀ (by positivity)).mp hu
    calc
      _ ≤ 8*γ*(|bandPrice m|+1)*(C*r^(m-1)) := mul_le_mul
        (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (by linarith)) (by positivity))
        hpc hp (by positivity)
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hv (pow_pos hr (m-1)).le]
  have h₂ : 6*tailConstant m*(t*(1+|log t|)^(m+3)*p) ≤ η/3*r^(m-1) := by
    have hlog : (1+|log t|)^(m+3) ≤ logCost (m+3) t := by
      simpa only [pow_one] using logCost_dominates (j := 1) (by decide) (m+3) t
    have hh := mul_le_mul (mul_le_mul_of_nonneg_left hlog ht.le) hpc hp
      (mul_nonneg ht.le (zero_le_one.trans (logCost_ge_one _ _)))
    linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ 6*tailConstant m by positivity),
      mul_le_mul_of_nonneg_right he (pow_pos hr (m-1)).le]
  unfold errorCost tubeRate
  linarith only [h₁,h₂]

end Boundary

end DrumProof.Grid.Frequency
