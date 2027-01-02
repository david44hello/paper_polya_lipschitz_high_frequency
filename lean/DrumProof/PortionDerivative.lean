-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.AxialDerivative
public import DrumProof.InverseBand
public import DrumProof.AxialSections
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

set_option autoImplicit false

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter
open scoped InnerProductSpace FourierTransform SchwartzMap LineDeriv ContDiff

variable {m : ℕ} {S A : Set (E m)} {u : E m → ℝ}

/-- The angular Fourier multiplier for a directional derivative, including its phase. -/
theorem along_amplitude (e : E m) (hu : u ∈ testFunctions S) (ξ : E m) :
    amplitude (along e u) ξ = (↑⟪ξ,e⟫_ℝ * Complex.I) * amplitude u ξ := by
  have hc : HasCompactSupport (toC u) :=
    hu.2.1.comp_left (g := Complex.ofRealCLM) (map_zero _)
  have hs : ContDiff ℝ ∞ (toC u) := Complex.ofRealCLM.contDiff.comp hu.1
  let w := hc.toSchwartzMap hs
  have ht : toC (along e u) = ⇑(show SchwartzMap (E m) ℂ from ∂_{e} w) := by
    funext x
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    have he := (Complex.ofRealCLM.hasFDerivAt.comp x
      ((hu.1.differentiable (by simp)).differentiableAt.hasFDerivAt)).fderiv
    change _ = fderiv ℝ (Complex.ofRealCLM ∘ u) x e
    rw [he]
    rfl
  have hg : (fun x : E m => ⟪x,e⟫_ℝ).HasTemperateGrowth :=
    ((innerSL ℝ).flip e).hasTemperateGrowth
  have hF (η : E m) : 𝓕 (toC (along e u)) η =
      (↑(2 * π * ⟪η,e⟫_ℝ) * Complex.I) * 𝓕 (toC u) η := by
    rw [ht,← SchwartzMap.fourier_coe,SchwartzMap.fourier_lineDerivOp_eq]
    simp only [smul_apply,SchwartzMap.smulLeftCLM_apply hg,Complex.real_smul,
      smul_eq_mul,SchwartzMap.fourier_coe]
    change (2 * (π:ℂ) * Complex.I) * (↑⟪η,e⟫_ℝ * 𝓕 (toC u) η) = _
    push_cast
    ring
  rw [amplitude,amplitude,hF,real_inner_smul_left,← mul_assoc (2*π),
    mul_inv_cancel₀ (by positivity),one_mul,mul_left_comm (normal m : ℂ)]

/-- Restricting the frequencies to a measurable set commutes with differentiation
along every affine line. -/
theorem portion_deriv (e : E m) (hu : u ∈ testFunctions S) (ha : MeasurableSet A)
    (t : ℝ) (z : E m) :
    HasDerivAt (fun s : ℝ => portion A u (s • e + z))
      (portion A (along e u) (t • e + z)) t := by
  let K (s : ℝ) (ξ : E m) :=
    (normal m : ℂ) * Complex.exp (↑⟪ξ,s • e + z⟫_ℝ * Complex.I)
  let F (v : E m → ℝ) (s : ℝ) (ξ : E m) := K s ξ * A.indicator (amplitude v) ξ
  let G (s : ℝ) (ξ : E m) :=
    K s ξ * ((↑⟪ξ,e⟫_ℝ * Complex.I) * A.indicator (amplitude u) ξ)
  have hi {v : E m → ℝ} (hv : v ∈ testFunctions S) (s : ℝ) : Integrable (F v s) := by
    unfold F K
    refine ((amplitude_integrable hv).indicator ha).bdd_mul (c := ‖(normal m : ℂ)‖)
      (by fun_prop) ?_
    exact Eventually.of_forall fun ξ => by
      rw [norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one]
  have hG : G = F (along e u) := by
    funext s ξ
    unfold G F
    rw [funext (along_amplitude e hu),Set.indicator_mul_right]
  have hb (ξ : E m) (s : ℝ) : ‖G s ξ‖ ≤ ‖amplitude (along e u) ξ‖ * normal m := by
    have hn : 0 ≤ normal m := Real.sqrt_nonneg _
    have hm : |⟪ξ,e⟫_ℝ| * ‖amplitude u ξ‖ = ‖amplitude (along e u) ξ‖ := by
      apply (sq_eq_sq₀ (by positivity) (norm_nonneg _)).mp
      rw [mul_pow,sq_abs,along_spectrum e hu]
    simp only [G,K,norm_mul,Complex.norm_exp_ofReal_mul_I,Complex.norm_I,mul_one,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn]
    rw [mul_comm _ (normal m),← hm]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (norm_indicator_le_norm_self _ _) (abs_nonneg _)) hn
  have hd (ξ : E m) (s : ℝ) : HasDerivAt (fun a => F u a ξ) (G s ξ) s := by
    have hθ : HasDerivAt (fun a : ℝ => ⟪ξ,a • e + z⟫_ℝ) ⟪ξ,e⟫_ℝ s := by
      simp only [inner_add_right,real_inner_smul_right]
      simpa using ((hasDerivAt_id' s).mul_const ⟪ξ,e⟫_ℝ).add_const ⟪ξ,z⟫_ℝ
    refine ((((hθ.ofReal_comp.mul_const Complex.I).cexp.const_mul (normal m : ℂ)).mul_const
      (A.indicator (amplitude u) ξ))).congr_deriv ?_
    simp only [G,K,mul_assoc]
  have hv := along_test e hu
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F u) (F' := G)
    (bound := fun ξ => ‖amplitude (along e u) ξ‖ * normal m) (x₀ := t) (s := univ)
    (μ := volume) univ_mem (Eventually.of_forall fun s => (hi hu s).aestronglyMeasurable)
    (hi hu t) (by rw [hG]; exact (hi hv t).aestronglyMeasurable)
    (Eventually.of_forall fun ξ s _ => hb ξ s) ((amplitude_integrable hv).norm.mul_const _)
    (Eventually.of_forall fun ξ s _ => hd ξ s)).2
  rw [hG] at h
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h

theorem portion_deriv_continuous (e : E m) (hu : u ∈ testFunctions S) (ha : MeasurableSet A) :
    Continuous (portion A (along e u)) :=
  portion_continuous (along_test e hu) ha

end DrumProof.Grid.Frequency
