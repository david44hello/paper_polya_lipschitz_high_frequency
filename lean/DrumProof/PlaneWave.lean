-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.FourierRestriction
public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open MeasureTheory Set Real LowBand Filter
open scoped ENNReal

variable {Ξ Y H F W : Type} [MeasurableSpace Ξ] [MeasurableSpace Y]
    [TopologicalSpace Y] [OpensMeasurableSpace Y]
    {κ : Measure Ξ} {ν : Measure Y}
    {d : Ξ → ℝ} {θ : Y → Ξ → ℝ} {c : ℝ}

def wave (c : ℝ) (d : Ξ → ℝ) (θ : Y → Ξ → ℝ) (y : Y) (t : Ξ) : ℂ :=
  (c * √(d t) : ℝ) * Complex.exp (θ y t * Complex.I)

omit [MeasurableSpace Y] [TopologicalSpace Y] [OpensMeasurableSpace Y] in
theorem wave_sq (c : ℝ) (hd : 0 ≤ᵐ[κ] d) (θ : Y → Ξ → ℝ) (y : Y) :
    (fun t => ‖wave c d θ y t‖^2) =ᵐ[κ] fun t => c^2*d t := by
  filter_upwards [hd] with t ht
  simp only [wave,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,mul_pow,sq_sqrt ht]

omit [MeasurableSpace Y] [TopologicalSpace Y] [OpensMeasurableSpace Y] in
theorem wave_mem (c : ℝ) (hd : 0 ≤ᵐ[κ] d) (hi : Integrable d κ)
    (ht : ∀ y, Measurable (θ y)) (y : Y) : MemLp (wave c d θ y) 2 κ := by
  have hm : AEStronglyMeasurable (wave c d θ y) κ := by
    have hh := hi.aestronglyMeasurable
    have ht' := (ht y).aestronglyMeasurable (μ := κ)
    unfold wave
    fun_prop
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  exact (hi.const_mul _).congr (wave_sq c hd θ y).symm

omit [MeasurableSpace Y] [OpensMeasurableSpace Y] in
theorem row_continuous [FirstCountableTopology Y] (c : ℝ) (hd : 0 ≤ᵐ[κ] d) (hi : Integrable d κ)
    (ht : ∀ y, Measurable (θ y)) (hc : ∀ t, Continuous (fun y => θ y t))
    {u : Ξ → ℂ} (hu : MemLp u 2 κ) :
    Continuous (fun y => row κ (wave c d θ y) u) := by
  have hm := wave_mem c hd hi ht
  rcases isEmpty_or_nonempty Y with h|h
  · exact continuous_iff_continuousAt.mpr fun y => isEmptyElim y
  let y₀ := Classical.choice h
  have h₀ : Integrable (fun t => ‖wave c d θ y₀ t‖ * ‖u t‖) κ :=
    (hm y₀).norm.integrable_mul hu.norm
  apply Complex.continuous_re.comp
  refine continuous_of_dominated
    (F := fun y t => wave c d θ y t * u t)
    (fun y => (hm y).aestronglyMeasurable.mul hu.aestronglyMeasurable) ?_ h₀ ?_
  · intro y
    exact Eventually.of_forall fun t => by
      simp only [wave,norm_mul,Complex.norm_exp_ofReal_mul_I,le_refl]
  exact Eventually.of_forall fun t => by unfold wave; fun_prop

variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {domain : Submodule ℝ H} {P : H →ₗ[ℝ] F} {R : H →ₗ[ℝ] W}
    {g : H →ₗ[ℝ] Ξ → ℂ}

/-- Restriction against an arbitrary finite measure. The phase is real,
measurable in frequency and continuous in the point of evaluation. -/
theorem wave_trace [FirstCountableTopology Y] [IsFiniteMeasure ν] (c : ℝ) (hd : 0 ≤ᵐ[κ] d) (hi : Integrable d κ)
    (ht : ∀ y, Measurable (θ y)) (hc : ∀ t, Continuous (fun y => θ y t))
    (hg : ∀ v ∈ domain, MemLp (g v) 2 κ)
    (hb : ∀ v ∈ domain, (∫ t, ‖g v t‖^2 ∂κ) ≤ ‖P v‖^2)
    (he : ∀ v ∈ domain, ‖R v‖^2 = ∫ y, row κ (wave c d θ y) (g v) ^ 2 ∂ν) :
    TraceBound domain P R (c^2 * (∫ t, d t ∂κ) * ν.real univ) := by
  have hm := wave_mem c hd hi ht
  have hs y : (∫ t, ‖wave c d θ y t‖^2 ∂κ) = c^2 * ∫ t, d t ∂κ :=
    (integral_congr_ae (wave_sq c hd θ y)).trans (integral_const_mul _ _)
  refine fourier_trace _ hg hb hm (fun y => (hs y).le) ?_ he
  intro v hv
  apply (integrable_const (c^2 * (∫ t, d t ∂κ) * (∫ t, ‖g v t‖^2 ∂κ))).mono_nonneg
  · exact ((row_continuous c hd hi ht hc (hg v hv)).pow 2).aestronglyMeasurable
  · exact Eventually.of_forall fun _ => sq_nonneg _
  exact Eventually.of_forall fun y => (row_bound (hm y) (hg v hv)).trans_eq
    (congrArg (· * (∫ t, ‖g v t‖^2 ∂κ)) (hs y))

end DrumProof.Grid.Frequency
