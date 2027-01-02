-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.Variational
public import DrumProof.OpeningRestriction
public import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open MeasureTheory Set Real Filter
open scoped FourierTransform RealInnerProductSpace ContDiff ENNReal

variable {m : ℕ} {S : Set (E m)} {u : E m → ℝ}

def normal (m : ℕ) := √((2*π)^m)⁻¹

theorem normal_sq (m : ℕ) : normal m ^ 2 = ((2*π)^m)⁻¹ := by
  unfold normal
  rw [sq_sqrt (by positivity)]

/-- Angular variable ξ, unitary normalization. Mathlib uses cycles per unit. -/
def amplitude (u : E m → ℝ) (ξ : E m) :=
  (normal m : ℂ) * 𝓕 (toC u) ((2*π)⁻¹ • ξ)

theorem amplitude_continuous (hu : u ∈ testFunctions S) : Continuous (amplitude u) := by
  have h : Continuous (𝓕 (toC u)) :=
    VectorFourier.fourierIntegral_continuous (L := innerₗ (E m)) Real.continuous_fourierChar
      continuous_inner (toC_integrable hu)
  exact continuous_const.mul (h.comp (show Continuous (fun ξ : E m => (2*π)⁻¹ • ξ) by fun_prop))

theorem amplitude_norm (u : E m → ℝ) (ξ : E m) :
    ‖amplitude u ξ‖^2 = ((2*π)^m)⁻¹ * ‖𝓕 (toC u) ((2*π)⁻¹ • ξ)‖^2 := by
  rw [amplitude,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,normal_sq]

private theorem undo_scale {f : E m → ℝ} (hi : Integrable f) :
    Integrable (fun ξ : E m => ((2*π)^m)⁻¹ * f ((2*π)⁻¹ • ξ)) ∧
    (∫ ξ : E m, ((2*π)^m)⁻¹ * f ((2*π)⁻¹ • ξ)) = ∫ ξ, f ξ := by
  refine ⟨(hi.comp_smul (by positivity : (2*π)⁻¹ ≠ 0)).const_mul _,?_⟩
  rw [integral_const_mul,Measure.integral_comp_inv_smul_of_nonneg volume f (by positivity),
    smul_eq_mul,← mul_assoc,finrank_euclideanSpace_fin,inv_mul_cancel₀ (by positivity),one_mul]

theorem amplitude_mass (hu : u ∈ testFunctions S) :
    MemLp (amplitude u) 2 ∧ (∫ ξ, ‖amplitude u ξ‖^2) = mass u := by
  obtain ⟨hi,he⟩ := mass_eq_fourier hu
  rw [memLp_two_iff_integrable_sq_norm (amplitude_continuous hu).aestronglyMeasurable,he]
  simp_rw [amplitude_norm]
  exact undo_scale hi

theorem amplitude_energy (hu : u ∈ testFunctions S) :
    Integrable (fun ξ => ‖ξ‖^2 * ‖amplitude u ξ‖^2) ∧
    (∫ ξ, ‖ξ‖^2 * ‖amplitude u ξ‖^2) = energy u := by
  obtain ⟨hi,he⟩ := energy_eq_fourier hu
  have hk (ξ : E m) : kin ((2*π)⁻¹ • ξ) = ‖ξ‖^2 := by
    rw [kin,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
      ← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
  have h := undo_scale hi
  simp_rw [hk] at h
  rw [he]
  simp_rw [amplitude_norm,mul_left_comm (‖_‖^2) (((2*π)^m)⁻¹)]
  exact h

theorem spectrum_integrable (hu : u ∈ testFunctions S) : Integrable (𝓕 (toC u)) := by
  have h₁ : HasCompactSupport (toC u) :=
    hu.2.1.comp_left (g := Complex.ofRealCLM) (map_zero _)
  have h₂ : ContDiff ℝ ∞ (toC u) := Complex.ofRealCLM.contDiff.comp hu.1
  let w := h₁.toSchwartzMap h₂
  have h := (𝓕 w).integrable (μ := (volume : Measure (E m)))
  rw [SchwartzMap.fourier_coe] at h
  exact h

theorem amplitude_integrable (hu : u ∈ testFunctions S) : Integrable (amplitude u) :=
  ((spectrum_integrable hu).comp_smul (by positivity : (2*π)⁻¹ ≠ 0)).const_mul _

theorem reconstruct (hu : u ∈ testFunctions S) (y : E m) :
    evaluate volume (normal m) (fun y ξ => ⟪ξ,y⟫) (amplitude u) y = u y := by
  have hc : Continuous (toC u) := Complex.continuous_ofReal.comp hu.1.continuous
  have h := congrFun (hc.fourierInv_fourier_eq (toC_integrable hu) (spectrum_integrable hu)) y
  rw [Real.fourierInv_eq'] at h
  let F := fun ξ : E m => Complex.exp ((↑(2*π*⟪ξ,y⟫) : ℂ)*Complex.I) * 𝓕 (toC u) ξ
  have hs := Measure.integral_comp_inv_smul_of_nonneg volume F (show 0 ≤ 2*π by positivity)
  have eq : (fun ξ => (normal m : ℂ)*Complex.exp (↑⟪ξ,y⟫*Complex.I)*amplitude u ξ) =
      fun ξ => (normal m)^2 • F ((2*π)⁻¹ • ξ) := by
    funext ξ
    unfold F amplitude
    rw [real_inner_smul_left,← mul_assoc (2*π),mul_inv_cancel₀ (by positivity),one_mul,
      Complex.real_smul,Complex.ofReal_pow]
    ring
  have hf : (∫ ξ, F ξ) = toC u y := h
  unfold evaluate
  rw [eq,integral_smul,hs,finrank_euclideanSpace_fin,hf,smul_smul,normal_sq,
    inv_mul_cancel₀ (by positivity),one_smul]
  exact Complex.ofReal_re _

theorem amplitude_L2 (h₁ : Integrable u) (h₂ : MemLp u 2) :
    MemLp (amplitude u) 2 ∧ (∫ ξ, ‖amplitude u ξ‖^2) = mass u := by
  have hi : Integrable (toC u) := Complex.ofRealCLM.integrable_comp h₁
  have hm : MemLp (toC u) 2 := Complex.ofRealCLM.comp_memLp' h₂
  obtain ⟨hf,he⟩ := plancherel_core hi hm
  have hc : Continuous (𝓕 (toC u)) :=
    VectorFourier.fourierIntegral_continuous (L := innerₗ (E m)) Real.continuous_fourierChar
      continuous_inner hi
  have h : Continuous (amplitude u) := continuous_const.mul
    (hc.comp (show Continuous (fun ξ : E m => (2*π)⁻¹ • ξ) by fun_prop))
  rw [memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable]
  simp_rw [amplitude_norm]
  obtain ⟨hh,ha⟩ := undo_scale hf
  exact ⟨hh,(ha.trans he).trans (by simp [toC,mass])⟩

variable {Y : Type} [AddCommGroup Y] [Module ℝ Y]

def transform (J : Y →ₗ[ℝ] Lp ℝ 2 (volume : Measure (E m)))
    (hJ : ∀ v, Integrable (J v)) : Y →ₗ[ℝ] E m → ℂ where
  toFun v := amplitude (J v)
  map_add' v w := by
    have hv : Integrable (toC (J v)) := Complex.ofRealCLM.integrable_comp (hJ v)
    have hw : Integrable (toC (J w)) := Complex.ofRealCLM.integrable_comp (hJ w)
    have he : toC (J (v+w)) =ᵐ[volume] toC (J v) + toC (J w) := by
      rw [map_add]
      filter_upwards [Lp.coeFn_add (J v) (J w)] with x hx
      simp only [toC,hx,Pi.add_apply,Complex.ofReal_add]
    have ha : 𝓕 (toC (J v) + toC (J w)) = 𝓕 (toC (J v)) + 𝓕 (toC (J w)) :=
      VectorFourier.fourierIntegral_add (L := innerₗ (E m)) Real.continuous_fourierChar
        continuous_inner hv hw
    funext ξ
    simp only [amplitude,Real.fourier_congr_ae he,ha,Pi.add_apply,mul_add]
  map_smul' a v := by
    have he : toC (J (a • v)) =ᵐ[volume] a • toC (J v) := by
      rw [map_smul]
      filter_upwards [Lp.coeFn_smul a (J v)] with x hx
      simp [toC,hx]
    funext ξ
    simp only [amplitude,Real.fourier_congr_ae he,Real.fourier_eq,Pi.smul_apply,RingHom.id_apply]
    simp_rw [smul_comm _ a,integral_smul,mul_smul_comm]

end DrumProof.Grid.Frequency
