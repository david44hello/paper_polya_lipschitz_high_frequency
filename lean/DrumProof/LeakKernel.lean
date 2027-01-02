-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.OffBand
public import DrumProof.Oscillation
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open MeasureTheory Set Real Filter Barrier LowBand
open scoped InnerProductSpace ENNReal FourierTransform

variable {m : ℕ} {S : Set (E m)} (hS : MeasurableSet S) (hf : volume S ≠ ⊤)

def lowImage (hS : MeasurableSet S) (x : FourierSpace m) :=
  (sectionMetric hS).Q (root m x)

def planeSize (hS : MeasurableSet S) (hf : volume S ≠ ⊤) (ξ : E m) (F : ℂ →L[ℝ] ℝ) :=
  ‖root m ((sectionMetric hS).J (component hS hf ξ F))‖^2

def rowSize (hS : MeasurableSet S) (hf : volume S ≠ ⊤) (ξ : E m) :=
  planeSize hS hf ξ Complex.reCLM + planeSize hS hf ξ Complex.imCLM

theorem component_leak (x : FourierSpace m) (ξ : E m) (F : ℂ →L[ℝ] ℝ) :
    ⟪root m ((sectionMetric hS).J (component hS hf ξ F)),x⟫_ℝ =
      F (𝓕 (toC (lowImage hS x).val) ξ) := by
  rw [real_inner_comm,← root_symm m x,← (sectionMetric hS).adj,← component_pair hS hf]
  rfl

theorem leak_bessel {n : ℕ} (v : Fin n → FourierSpace m)
    (h : Short LinearMap.id v) (ξ : E m) :
    ∑ i, ‖𝓕 (toC (lowImage hS (v i)).val) ξ‖^2 ≤ rowSize hS hf ξ := by
  have hh (F : ℂ →L[ℝ] ℝ) := bessel (P := LinearMap.id) v
    (root m ((sectionMetric hS).J (component hS hf ξ F))) h
  have ht := add_le_add (hh Complex.reCLM) (hh Complex.imCLM)
  rw [← Finset.sum_add_distrib] at ht
  simpa only [rowSize,planeSize,LinearMap.id_apply,component_leak,Complex.sq_norm,
    Complex.normSq_apply,← sq,Complex.reCLM_apply,Complex.imCLM_apply] using ht

include hf in
theorem leak_norm (J : ℝ) (x : FourierSpace m) :
    ‖upperMap J m ((sectionMetric hS).leak x)‖^2 =
      ∫ ξ in shell m J, ‖𝓕 (toC (lowImage hS x).val) ξ‖^2 := by
  rw [← norm_integral,← integral_indicator (shell_meas _ _)]
  apply integral_congr_ae
  filter_upwards [upper_ae J ((sectionMetric hS).leak x),
    embedding_ae _ (section_integrable hS hf (lowImage hS x))] with ξ h h'
  rw [h]
  by_cases hz : ξ ∈ shell m J
  · rw [indicator_of_mem hz,indicator_of_mem hz]
    exact congrArg (fun z => ‖z‖^2) h'
  rw [indicator_of_notMem hz,indicator_of_notMem hz,norm_zero,zero_pow (by decide : 2 ≠ 0)]

/-- Direct finite Bessel estimate for the off-band part of the projection.
The kernel has only the two rows from the real and imaginary components. -/
theorem upper_leak (J : ℝ) {C : ℝ}
    (hi : IntegrableOn (rowSize hS hf) (shell m J))
    (he : (∫ ξ in shell m J, rowSize hS hf ξ) ≤ C) :
    TraceBound ⊤ LinearMap.id ((upperMap J m).comp (sectionMetric hS).leak) C := by
  intro n v _ h
  have hh i : Integrable (fun ξ => ‖𝓕 (toC (lowImage hS (v i)).val) ξ‖^2) :=
    (plancherel_core (Complex.ofRealCLM.integrable_comp (section_integrable hS hf _))
      (Complex.ofRealCLM.comp_memLp _)).1
  simp only [LinearMap.comp_apply,leak_norm hS hf]
  rw [← integral_finsetSum _ (fun i _ => (hh i).integrableOn)]
  exact (integral_mono (integrable_finsetSum _ fun i _ => (hh i).integrableOn)
    hi (leak_bessel hS hf v h)).trans he

end DrumProof.Grid.Frequency
