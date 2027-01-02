-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.LeakShift
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open MeasureTheory Set Real Filter Metric
open scoped InnerProductSpace ENNReal FourierTransform

variable {m : ℕ} {S : Set (E m)} (hS : MeasurableSet S) (hf : volume S ≠ ⊤)

include hS hf in
theorem indicator_integrable :
    Integrable (S.indicator (fun _ => (1:ℂ))) (volume : Measure (E m)) :=
  (integrableOn_const hf).integrable_indicator hS

include hS hf in
theorem spectrum_continuous : Continuous (indicatorSpectrum S) :=
  VectorFourier.fourierIntegral_continuous (L := innerₗ (E m)) Real.continuous_fourierChar
    continuous_inner (indicator_integrable hS hf)

include hS in
theorem spectrum_bound (y : E m) : ‖indicatorSpectrum S y‖ ≤ vol S := by
  apply (Real.norm_fourier_le_integral_norm _ _).trans_eq
  have h : (fun x => ‖S.indicator (fun _ => (1:ℂ)) x‖) =
      S.indicator (fun _ => (1:ℝ)) := by
    funext x
    by_cases hx : x ∈ S <;> simp [hx]
  rw [h,integral_indicator hS,setIntegral_const,smul_eq_mul,mul_one]
  rfl

def power (S : Set (E m)) (y : E m) := ‖indicatorSpectrum S y‖^2

include hS hf in
theorem power_integrable : Integrable (power S) ∧ (∫ y, power S y) = vol S := by
  have hm : MemLp (S.indicator (fun _ => (1:ℂ))) 2 volume := by
    have : IsFiniteMeasure (volume.restrict S) := ⟨by simpa using hf.lt_top⟩
    exact (memLp_indicator_iff_restrict hS.nullMeasurableSet).mpr (memLp_const _)
  obtain ⟨hi,he⟩ := plancherel_core (indicator_integrable hS hf) hm
  have h : (fun x => ‖S.indicator (fun _ => (1:ℂ)) x‖^2) =
      S.indicator (fun _ => (1:ℝ)) := by
    funext x
    by_cases hx : x ∈ S <;> simp [hx]
  rw [h,integral_indicator hS,setIntegral_const,smul_eq_mul,mul_one] at he
  exact ⟨hi,he⟩

def radius := (2*π)⁻¹

theorem radius_pos : 0 < radius := by unfold radius; positivity

theorem in_shell {J : ℝ} {ξ : E m} (hx : ξ ∈ shell m J) :
    radius < ‖ξ‖ ∧ ‖ξ‖ ≤ |J| * radius := by
  change 1 < (2*π*‖ξ‖)^2 ∧ (2*π*‖ξ‖)^2 ≤ J^2 at hx
  unfold radius
  rw [inv_lt_iff_one_lt_mul₀ (by positivity),← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  have h := show 0 ≤ 2*π*‖ξ‖ by positivity
  constructor <;> nlinarith only [hx.1,hx.2,h,sq_abs J,abs_nonneg J]

theorem shell_finite (m : ℕ) (J : ℝ) : volume (shell m J) ≠ ⊤ :=
  measure_ne_top_of_subset (show shell m J ⊆ closedBall 0 (|J| * radius) from
    fun _ hx => mem_closedBall_zero_iff.mpr (in_shell hx).2) measure_closedBall_lt_top.ne

def layer (z y : E m) := if radius < ‖z‖ + ‖y‖ then f (kin z) else 0
def lossWindow (y : E m) := ∫ z, layer z y

theorem layer_bound (z y : E m) : 0 ≤ layer z y ∧ layer z y ≤ f (kin z) := by
  have h : 0 ≤ f (kin z) := sqrt_nonneg _
  unfold layer
  split <;> exact ⟨by first | exact h | exact le_rfl,by first | exact h | exact le_rfl⟩

theorem layer_meas (m : ℕ) : Measurable (fun p : E m × E m => layer p.1 p.2) :=
  Measurable.ite (measurableSet_lt measurable_const (by fun_prop))
    (by unfold f kin; fun_prop) measurable_const

theorem crossing {J : ℝ} (z : E m) {ξ : E m} (hx : ξ ∈ shell m J) :
    layer z (z+ξ) = f (kin z) ∧ layer z (z-ξ) = f (kin z) := by
  have ht := (in_shell hx).1
  have h₁ := norm_sub_le (z+ξ) z
  have h₂ := norm_sub_le z (z-ξ)
  rw [add_sub_cancel_left] at h₁
  rw [sub_sub_cancel] at h₂
  exact ⟨ite_eq_left (by linarith),ite_eq_left (by linarith)⟩

end DrumProof.Grid.Frequency
