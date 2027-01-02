-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.PlaneWave
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open MeasureTheory Set Real LowBand Filter

variable {Ξ Y H F W : Type} [MeasurableSpace Ξ] [MeasurableSpace Y]
    [TopologicalSpace Y] [OpensMeasurableSpace Y] [FirstCountableTopology Y]
    {κ : Measure Ξ} {ν : Measure Y}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {domain : Submodule ℝ H} {P : H →ₗ[ℝ] F} {R : H →ₗ[ℝ] W}
    {g : H →ₗ[ℝ] Ξ → ℂ} {s : Ξ → ℝ} {θ : Y → Ξ → ℝ}

/-- The real part of the inverse Fourier integral with normalization c. -/
def evaluate (κ : Measure Ξ) (c : ℝ) (θ : Y → Ξ → ℝ) (u : Ξ → ℂ) (y : Y) :=
  (∫ t, (c:ℂ) * Complex.exp (θ y t * Complex.I) * u t ∂κ).re

def weighted {X : Type} [AddCommGroup X] [Module ℝ X]
    (s : Ξ → ℝ) (g : X →ₗ[ℝ] Ξ → ℂ) : X →ₗ[ℝ] Ξ → ℂ where
  toFun v t := (√(s t) : ℂ) * g v t
  map_add' v w := by ext1 t; simp [mul_add]
  map_smul' a v := by ext1 t; simp; ring

omit [MeasurableSpace Y] [TopologicalSpace Y] [OpensMeasurableSpace Y] [FirstCountableTopology Y] in
theorem cancel_weight (c : ℝ) (hs : ∀ᵐ t ∂κ, 0 < s t) (θ : Y → Ξ → ℝ)
    (v : H) (y : Y) :
    row κ (wave c (fun t => (s t)⁻¹) θ y) (weighted s g v) = evaluate κ c θ (g v) y := by
  unfold row evaluate
  apply congrArg Complex.re
  apply integral_congr_ae
  filter_upwards [hs] with t ht
  have hh : √((s t)⁻¹) * √(s t) = 1 := by
    rw [sqrt_inv, inv_mul_cancel₀ (sqrt_pos.mpr ht).ne']
  have hc : (↑(√((s t)⁻¹)) : ℂ) * ↑(√(s t)) = 1 := by exact_mod_cast hh
  change (↑(c * √((s t)⁻¹)) : ℂ) * _ * ((↑(√(s t)) : ℂ) * g v t) = _
  rw [Complex.ofReal_mul]
  linear_combination (c:ℂ) * Complex.exp (θ y t * Complex.I) * g v t * hc

theorem restriction_trace [IsFiniteMeasure ν] (c : ℝ)
    (hs : ∀ᵐ t ∂κ, 0 < s t) (hs' : Measurable s)
    (hi : Integrable (fun t => (s t)⁻¹) κ)
    (ht : ∀ y, Measurable (θ y)) (hc : ∀ t, Continuous (fun y => θ y t))
    (hg : ∀ v ∈ domain, AEStronglyMeasurable (g v) κ)
    (hi' : ∀ v ∈ domain, Integrable (fun t => s t * ‖g v t‖^2) κ)
    (hb : ∀ v ∈ domain, (∫ t, s t * ‖g v t‖^2 ∂κ) ≤ ‖P v‖^2)
    (he : ∀ v ∈ domain, ‖R v‖^2 = ∫ y, evaluate κ c θ (g v) y ^ 2 ∂ν) :
    TraceBound domain P R (c^2 * (∫ t, (s t)⁻¹ ∂κ) * ν.real univ) := by
  have eq (v : H) : (fun t => ‖weighted s g v t‖^2) =ᵐ[κ] fun t => s t * ‖g v t‖^2 := by
    filter_upwards [hs] with t h
    change ‖(↑(√(s t)) : ℂ) * g v t‖^2 = _
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,sq_sqrt h.le]
  refine wave_trace (g := weighted s g) c (hs.mono fun _ ht => inv_nonneg.mpr ht.le)
    hi ht hc ?_ ?_ ?_
  · intro v hv
    have hm : AEStronglyMeasurable (weighted s g v) κ := by
      exact (Complex.continuous_ofReal.measurable.comp
        (Real.continuous_sqrt.measurable.comp hs')).aestronglyMeasurable.mul (hg v hv)
    exact (memLp_two_iff_integrable_sq_norm hm).mpr ((hi' v hv).congr (eq v).symm)
  · intro v hv
    exact (integral_congr_ae (eq v)).trans_le (hb v hv)
  intro v hv
  simp_rw [cancel_weight c hs θ v, he v hv]

end DrumProof.Grid.Frequency
