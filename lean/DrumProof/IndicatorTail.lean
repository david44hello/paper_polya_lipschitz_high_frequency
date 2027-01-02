-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.TailAverage
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open MeasureTheory Set Filter Real Metric
open scoped ENNReal InnerProductSpace FourierTransform symmDiff

variable {m : ℕ} {S : Set (E m)}

theorem char_sq (x : ℝ) (w : ℂ) :
    ‖w - Real.fourierChar (-x) • w‖^2 = (2-2*cos (2*π*x))*‖w‖^2 := by
  rw [Circle.smul_def,smul_eq_mul,← one_sub_mul,norm_mul,mul_pow,Real.fourierChar_apply]
  congr 1
  rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,Complex.one_re,Complex.one_im,
    mul_neg,cos_neg,sin_neg]
  linear_combination sin_sq_add_cos_sq (2*π*x)

theorem change_power (hS : MeasurableSet S) (hf : volume S ≠ ⊤) (j : Fin m) (t : ℝ) :
    Integrable (fun ξ => swing (ξ j) t * power S ξ) ∧
    (∫ ξ, swing (ξ j) t * power S ξ) = change S (t • EuclideanSpace.single j 1) := by
  let z := t • EuclideanSpace.single j (1:ℝ)
  let u := S.indicator (fun _ => (1:ℂ))
  let v := fun x => u (x-z)
  have hi : Integrable u := indicator_integrable hS hf
  have hj : Integrable v :=
    (measurePreserving_sub_right volume z).integrable_comp_of_integrable hi
  have hu : MemLp u 2 := by
    have : IsFiniteMeasure (volume.restrict S) := ⟨by simpa using hf.lt_top⟩
    exact (memLp_indicator_iff_restrict hS.nullMeasurableSet).mpr (memLp_const _)
  have hv : MemLp v 2 := hu.comp_measurePreserving (measurePreserving_sub_right volume z)
  have he : (fun ξ => ‖𝓕 (u-v) ξ‖^2) = fun ξ => swing (ξ j) t * power S ξ := by
    funext ξ
    have ha : v = u ∘ (fun x => x + -z) := by ext1; simp [v,sub_eq_add_neg]
    have hh : 𝓕 v ξ = Real.fourierChar (-⟪z,ξ⟫_ℝ) • 𝓕 u ξ := by
      rw [ha,← inner_neg_left]
      exact congrFun (VectorFourier.fourierIntegral_comp_add_right
        Real.fourierChar volume (innerₗ (E m)) u (-z)) ξ
    have hz : ⟪z,ξ⟫_ℝ = t * ξ j := by
      unfold z
      rw [real_inner_smul_left,real_inner_comm]
      simp [EuclideanSpace.inner_single_right]
    rw [Translation.fourier_diff hi hj,hh,char_sq,hz,show 2*π*(t*ξ j) = 2*π*ξ j*t by ring]
    rfl
  have hd : (fun x => ‖(u-v) x‖^2) = (S ∆ shift S z).indicator (fun _ => (1:ℝ)) := by
    funext x
    rw [Pi.sub_apply,shift_preimage]
    by_cases hx : x ∈ S <;> by_cases hx' : x-z ∈ S <;>
      simp [u,v,hx,hx',← sub_eq_add_neg,Set.mem_symmDiff]
  have hshift : MeasurableSet (shift S z) := by
    rw [shift_preimage]
    exact hS.preimage (by fun_prop)
  have h := plancherel_core (hi.sub hj) (hu.sub hv)
  rw [he,hd,integral_indicator (hS.symmDiff hshift),setIntegral_const,smul_eq_mul,mul_one] at h
  exact h

end DrumProof.Grid.Frequency
