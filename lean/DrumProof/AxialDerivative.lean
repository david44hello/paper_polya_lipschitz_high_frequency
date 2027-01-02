-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.BallConditions
public import DrumProof.AxialSections
import Mathlib.Tactic

set_option autoImplicit false

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real
open scoped InnerProductSpace FourierTransform SchwartzMap LineDeriv ContDiff

variable {d : ℕ} {S : Set (E d)} {u : E d → ℝ} {e : E d}

def along (e : E d) (u : E d → ℝ) (x : E d) : ℝ := fderiv ℝ u x e

theorem along_test (e : E d) (hu : u ∈ testFunctions S) : along e u ∈ testFunctions S :=
  ⟨(hu.1.fderiv_right (by simp)).clm_apply contDiff_const,
    hu.2.1.fderiv_apply ℝ e, (tsupport_fderiv_apply_subset ℝ e).trans hu.2.2⟩

theorem along_spectrum (e : E d) (hu : u ∈ testFunctions S) (ξ : E d) :
    ‖amplitude (along e u) ξ‖^2 = ⟪ξ,e⟫_ℝ^2 * ‖amplitude u ξ‖^2 := by
  have hc : HasCompactSupport (toC u) :=
    hu.2.1.comp_left (g := Complex.ofRealCLM) (map_zero _)
  have hs : ContDiff ℝ ∞ (toC u) := Complex.ofRealCLM.contDiff.comp hu.1
  let w := hc.toSchwartzMap hs
  have ht : toC (along e u) = ⇑(show SchwartzMap (E d) ℂ from ∂_{e} w) := by
    funext x
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    have he := (Complex.ofRealCLM.hasFDerivAt.comp x
      ((hu.1.differentiable (by simp)).differentiableAt.hasFDerivAt)).fderiv
    change _ = fderiv ℝ (Complex.ofRealCLM ∘ u) x e
    rw [he]
    rfl
  have hg : (fun x : E d => ⟪x,e⟫_ℝ).HasTemperateGrowth :=
    ((innerSL ℝ).flip e).hasTemperateGrowth
  have hF (η : E d) : 𝓕 (toC (along e u)) η =
      (↑(2 * π * ⟪η,e⟫_ℝ) * Complex.I) * 𝓕 (toC u) η := by
    rw [ht,← SchwartzMap.fourier_coe,SchwartzMap.fourier_lineDerivOp_eq]
    simp only [smul_apply,SchwartzMap.smulLeftCLM_apply hg,Complex.real_smul,
      smul_eq_mul,SchwartzMap.fourier_coe]
    change (2 * (π:ℂ) * Complex.I) * (↑⟪η,e⟫_ℝ * 𝓕 (toC u) η) = _
    push_cast
    ring
  rw [amplitude,amplitude,hF,real_inner_smul_left,← mul_assoc (2*π),
    mul_inv_cancel₀ (by positivity),one_mul,mul_left_comm (normal d : ℂ),
    norm_mul,norm_mul (↑⟪ξ,e⟫_ℝ : ℂ),Complex.norm_I,mul_one,Complex.norm_real,
    Real.norm_eq_abs,mul_pow,sq_abs]

theorem along_deriv (f : Frame e) (hu : u ∈ testFunctions S) (t : ℝ) (y : E (d-1)) :
    HasDerivAt (fun s => sectionFn f u s y) (sectionFn f (along e u) t y) t := by
  have h : HasDerivAt (fun s : ℝ => s • e + f.trans y) e t := by
    simpa using ((hasDerivAt_id' t).smul_const e).add_const (f.trans y)
  exact (hu.1.differentiable (by simp) (f.point (t,y))).hasFDerivAt.comp_hasDerivAt t h

end DrumProof.Grid.Frequency
