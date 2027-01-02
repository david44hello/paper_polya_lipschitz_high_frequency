-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.ConeData
public import DrumProof.LocalKernel
public import DrumProof.LocalDensity
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open MeasureTheory Filter
open scoped FourierTransform ComplexConjugate Topology

set_option autoImplicit false

namespace Local

variable {m : ℕ} {p q : E m → ℂ}

/-- Uniform approximation of symbols gives approximation in operator norm. -/
lemma op_sub_bound (hp : Symbol p) (hq : Symbol q) {a : ℝ}
    (ha : ∀ ξ, ‖p ξ - q ξ‖ ≤ a) : ‖op p hp - op q hq‖ ≤ a := by
  apply ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (ha 0))
  intro v
  change ‖op p hp v - op q hq v‖ ≤ a * ‖v‖
  rw [← (fourierEmbedding m).norm_map (_ - _),map_sub,← (fourierEmbedding m).norm_map v]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (fourierEmbedding m (op p hp v))
    (fourierEmbedding m (op q hq v)),op_ae hp v,op_ae hq v] with ξ h hpξ hqξ
  rw [h,Pi.sub_apply,hpξ,hqξ,← sub_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right (ha ξ) (norm_nonneg _)

/-- The Fourier transform of a real integrable kernel is a symbol. -/
theorem kernel_symbol {k : E m → ℝ} (hi : Integrable k) : Symbol (𝓕 (toC k)) := by
  have hi' : Integrable (toC k) := Complex.ofRealCLM.integrable_comp hi
  refine ⟨VectorFourier.fourierIntegral_continuous (L := innerₗ (E m))
    Real.continuous_fourierChar continuous_inner hi',
    ⟨∫ x, ‖toC k x‖,fun ξ => Real.norm_fourier_le_integral_norm _ _⟩,fun ξ => ?_⟩
  rw [Real.fourier_eq',Real.fourier_eq',← integral_conj]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  simp [toC,inner_neg_right,smul_eq_mul,← Complex.exp_conj,map_ofNat]

/-- Symbols vanishing at infinity give controlled operators by finite-range
approximation with compactly supported kernels. -/
theorem symbol_controlled {m : ℕ} [NeZero m] {p : E m → ℂ} (hp : Symbol p)
    (ht : Tendsto p (cocompact (E m)) (𝓝 0)) : Controlled (op p hp) := by
  apply Approximable.controlled
  intro t ht'
  obtain ⟨k,hi,hc,he⟩ := kernel_density hp ht ht'
  obtain ⟨a,ha,hA⟩ := kernel_range hi hc (kernel_symbol hi)
  exact ⟨op _ (kernel_symbol hi),a,ha,hA,op_sub_bound hp (kernel_symbol hi) he⟩

end Local

end DrumProof.Grid.Frequency
