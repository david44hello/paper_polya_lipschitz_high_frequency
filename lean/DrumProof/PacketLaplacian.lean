-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.PacketWaves
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open MeasureTheory Set Real Filter
open scoped InnerProductSpace FourierTransform SchwartzMap LineDeriv ContDiff

variable {m : ℕ} {S : Set (E m)} {u : E m → ℝ}

def lap (u : E m → ℝ) := ∑ i, pd i (pd i u)
def packetFn (u : E m → ℝ) := u + lap u

theorem partial_test (hu : u ∈ testFunctions S) (i : Fin m) :
    pd i u ∈ testFunctions S :=
  ⟨(hu.1.fderiv_right (by simp)).clm_apply contDiff_const,
    hu.2.1.fderiv_apply ℝ (EuclideanSpace.single i 1),
    (tsupport_fderiv_apply_subset ℝ _).trans hu.2.2⟩

theorem packet_test (hu : u ∈ testFunctions S) : packetFn u ∈ testFunctions S :=
  (testFunctions S).add_mem hu ((testFunctions S).sum_mem
    fun i _ => partial_test (partial_test hu i) i)

theorem partial_fourier (hu : u ∈ testFunctions S) (i : Fin m) (ξ : E m) :
    𝓕 (toC (pd i u)) ξ = (2 * π * ξ i * Complex.I) * 𝓕 (toC u) ξ := by
  have hc : HasCompactSupport (toC u) :=
    hu.2.1.comp_left (g := Complex.ofRealCLM) (map_zero _)
  have hs : ContDiff ℝ ∞ (toC u) := Complex.ofRealCLM.contDiff.comp hu.1
  let w := hc.toSchwartzMap hs
  let v := EuclideanSpace.single i (1:ℝ)
  have ht : toC (pd i u) = ⇑(show SchwartzMap (E m) ℂ from ∂_{v} w) := by
    funext x
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    have he := (Complex.ofRealCLM.hasFDerivAt.comp x
      ((hu.1.differentiable (by simp)).differentiableAt.hasFDerivAt)).fderiv
    change _ = fderiv ℝ (Complex.ofRealCLM ∘ u) x v
    rw [he]
    rfl
  have hg : (fun x : E m => ⟪x,v⟫_ℝ).HasTemperateGrowth :=
    ((innerSL ℝ).flip v).hasTemperateGrowth
  have hh : ⟪ξ,v⟫_ℝ = ξ i := (EuclideanSpace.inner_single_right _ _ _).trans (by simp)
  rw [ht,← SchwartzMap.fourier_coe,SchwartzMap.fourier_lineDerivOp_eq]
  simp only [smul_apply,SchwartzMap.smulLeftCLM_apply hg,hh,Complex.real_smul,
    smul_eq_mul,SchwartzMap.fourier_coe]
  change (2 * (π:ℂ) * Complex.I) * (↑(ξ i) * 𝓕 (toC u) ξ) = _
  ring

private theorem transform_add {v : E m → ℝ} (hu : u ∈ testFunctions S)
    (hv : v ∈ testFunctions S) (ξ : E m) :
    𝓕 (toC (u+v)) ξ = 𝓕 (toC u) ξ + 𝓕 (toC v) ξ := by
  rw [show toC (u+v) = toC u + toC v by ext1; simp [toC]]
  exact congrFun (VectorFourier.fourierIntegral_add (L := innerₗ (E m))
    Real.continuous_fourierChar continuous_inner (toC_integrable hu) (toC_integrable hv)) _

theorem packet_fourier (hu : u ∈ testFunctions S) (ξ : E m) :
    𝓕 (toC (packetFn u)) ξ = (1-kin ξ) • 𝓕 (toC u) ξ := by
  let h := fun i => pd i (pd i u)
  have hi i : h i ∈ testFunctions S := partial_test (partial_test hu i) i
  have ht (A : Finset (Fin m)) :
      𝓕 (toC (∑ i ∈ A, h i)) ξ =
        ∑ i ∈ A, -(2 * (π:ℂ))^2 * (↑(ξ i))^2 * 𝓕 (toC u) ξ := by
    induction A using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty,Real.fourier_eq,toC,Pi.zero_apply,Complex.ofReal_zero,
        smul_zero,integral_zero]
    | @insert i A ha ih =>
      rw [Finset.sum_insert ha,Finset.sum_insert ha,
        transform_add (hi i) ((testFunctions S).sum_mem (fun j _ => hi j)),ih]
      congr 1
      unfold h
      rw [partial_fourier (partial_test hu i),partial_fourier hu]
      linear_combination (2 * (π:ℂ))^2 * (↑(ξ i))^2 * 𝓕 (toC u) ξ * Complex.I_sq
  rw [packetFn,lap,transform_add hu ((testFunctions S).sum_mem (fun j _ => hi j))]
  change _ + 𝓕 (toC (∑ i, h i)) ξ = _
  rw [ht,← Finset.sum_mul,← Finset.mul_sum,Complex.real_smul,kin,mul_pow (2*π),
    EuclideanSpace.real_norm_sq_eq]
  push_cast
  ring

end DrumProof.Grid.Frequency
