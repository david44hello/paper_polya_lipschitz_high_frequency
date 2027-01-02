-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.SectionIndex
public import DrumProof.PlaneParseval
public import DrumProof.Variational
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open MeasureTheory Set Filter Topology
open scoped ENNReal FourierTransform

/-- Lower semicontinuity of the Fourier kinetic energy on a section of finite volume. -/
theorem section_fatou {m : ℕ} {D : Set (E m)} {hD : MeasurableSet D} (hf : volume D ≠ ⊤)
    {x : ℕ → sectionSpace hD} {y : sectionSpace hD} (hx : Tendsto x atTop (𝓝 y))
    {a : ℕ → ℝ} {b : ℝ} (ha : Tendsto a atTop (𝓝 b))
    (hi : ∀ i, Integrable (fun ξ => kin ξ * ‖𝓕 (toC (x i).val) ξ‖^2))
    (hb : ∀ i, (∫ ξ, kin ξ * ‖𝓕 (toC (x i).val) ξ‖^2) ≤ a i) :
    Integrable (fun ξ => kin ξ * ‖𝓕 (toC y.val) ξ‖^2) ∧
      (∫ ξ, kin ξ * ‖𝓕 (toC y.val) ξ‖^2) ≤ b := by
  have hF (ξ : E m) : Tendsto (fun i => 𝓕 (toC (x i).val) ξ) atTop (𝓝 (𝓕 (toC y.val) ξ)) := by
    have h (F : ℂ →L[ℝ] ℝ) : Tendsto (fun i => F (𝓕 (toC (x i).val) ξ)) atTop
        (𝓝 (F (𝓕 (toC y.val) ξ))) := by
      simp_rw [← component_pair hD hf]
      exact hx.inner tendsto_const_nhds
    simpa only [Complex.reCLM_apply,Complex.imCLM_apply,Complex.re_add_im] using
      (h Complex.reCLM).ofReal.add ((h Complex.imCLM).ofReal.mul_const Complex.I)
  let g (u : sectionSpace hD) (ξ : E m) := kin ξ * ‖𝓕 (toC u.val) ξ‖^2
  have hn (u : sectionSpace hD) : 0 ≤ᵐ[volume] g u :=
    Eventually.of_forall fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hg (ξ : E m) : Tendsto (fun i => g (x i) ξ) atTop (𝓝 (g y ξ)) :=
    ((hF ξ).norm.pow 2).const_mul (kin ξ)
  have hbound : (∫⁻ ξ, ENNReal.ofReal (g y ξ)) ≤ ENNReal.ofReal b := by
    calc
      _ = ∫⁻ ξ, liminf (fun i => ENNReal.ofReal (g (x i) ξ)) atTop :=
        lintegral_congr fun ξ => (ENNReal.tendsto_ofReal (hg ξ)).liminf_eq.symm
      _ ≤ liminf (fun i => ∫⁻ ξ, ENNReal.ofReal (g (x i) ξ)) atTop :=
        lintegral_liminf_le' fun i => (hi i).aemeasurable.ennreal_ofReal
      _ ≤ liminf (fun i => ENNReal.ofReal (a i)) atTop := by
        refine liminf_le_liminf (Eventually.of_forall fun i => ?_)
        rw [← ofReal_integral_eq_lintegral_ofReal (hi i) (hn (x i))]
        exact ENNReal.ofReal_le_ofReal (hb i)
      _ = _ := (ENNReal.tendsto_ofReal ha).liminf_eq
  have hmeas : AEStronglyMeasurable (g y) volume :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun i => (hi i).aestronglyMeasurable)
      (Eventually.of_forall hg)
  have hy : Integrable (g y) :=
    ⟨hmeas,(hasFiniteIntegral_iff_ofReal (hn y)).mpr (hbound.trans_lt ENNReal.ofReal_lt_top)⟩
  have hb₀ : 0 ≤ b := ge_of_tendsto' ha fun i => (integral_nonneg_of_ae (hn (x i))).trans (hb i)
  rw [← ofReal_integral_eq_lintegral_ofReal hy (hn y)] at hbound
  exact ⟨hy,(ENNReal.ofReal_le_ofReal_iff hb₀).mp hbound⟩

end DrumProof.Grid.Frequency
