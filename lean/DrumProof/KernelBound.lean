-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.LowBand
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.LowBand
open Module MeasureTheory Set
open scoped InnerProductSpace

variable {H F W : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {domain : Submodule ℝ H} {P : H →ₗ[ℝ] F} {R : H →ₗ[ℝ] W}
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

theorem bessel {n : ℕ} (v : Fin n → H) (x : F)
    (h : ∀ a : Fin n → ℝ, ‖P (∑ i, a i • v i)‖^2 ≤ ∑ i, (a i)^2) :
    ∑ i, ⟪x,P (v i)⟫_ℝ^2 ≤ ‖x‖^2 := by
  let a := fun i => ⟪x,P (v i)⟫_ℝ
  let w := P (∑ i, a i • v i)
  have he : ⟪x,w⟫_ℝ = ∑ i, (a i)^2 := by
    unfold w
    rw [map_sum,inner_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul,real_inner_smul_right,sq]
  have hn := sq_nonneg ‖x-w‖
  rw [norm_sub_sq_real,he] at hn
  change ∑ i, (a i)^2 ≤ ‖x‖^2
  linarith only [hn,show ‖w‖^2 ≤ ∑ i, (a i)^2 from h a]

/-- Squared kernel mass bounds the sum of squared outputs, also for a singular output
measure. Use a disjoint union of the two output spaces for real and imaginary parts. -/
theorem kernel_bound (k : Ω → F) (hk : AEStronglyMeasurable k μ)
    (hi : Integrable (fun t => ‖k t‖^2) μ) {C : ℝ} (hc : (∫ t, ‖k t‖^2 ∂μ) ≤ C)
    (hr : ∀ x ∈ domain, ‖R x‖^2 = ∫ t, ⟪k t,P x⟫_ℝ^2 ∂μ) :
    TraceBound domain P R C := by
  intro n v hv h
  have hp (t : Ω) := bessel v (k t) h
  have hint (i) : Integrable (fun t => ⟪k t,P (v i)⟫_ℝ^2) μ := by
    have hm : AEStronglyMeasurable (fun t => ⟪k t,P (v i)⟫_ℝ) μ :=
      hk.inner aestronglyMeasurable_const
    apply hi.mono_nonneg (by simp_rw [sq]; exact hm.mul hm)
    · exact Filter.Eventually.of_forall fun _ => sq_nonneg _
    exact Filter.Eventually.of_forall fun t =>
      (Finset.single_le_sum (f := fun j => ⟪k t,P (v j)⟫_ℝ^2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ i)).trans (hp t)
  have he (i) := hr (v i) (hv i)
  simp_rw [he]
  rw [← integral_finsetSum Finset.univ (fun i _ => hint i)]
  exact (integral_mono (integrable_finsetSum _ fun i _ => hint i) hi hp).trans hc

/-- A uniform bound on row norms gives a cost proportional to the size of the output. -/
theorem kernel_measure [IsFiniteMeasure μ] (k : Ω → F) (hk : AEStronglyMeasurable k μ)
    (C : ℝ) (hc : ∀ᵐ t ∂μ, ‖k t‖^2 ≤ C)
    (hr : ∀ x ∈ domain, ‖R x‖^2 = ∫ t, ⟪k t,P x⟫_ℝ^2 ∂μ) :
    TraceBound domain P R (C*μ.real univ) := by
  have hi : Integrable (fun t => ‖k t‖^2) μ :=
    (integrable_const C).mono_nonneg (by simp_rw [sq]; exact hk.norm.mul hk.norm)
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) hc
  refine kernel_bound k hk hi ?_ hr
  exact (integral_mono_ae hi (integrable_const C) hc).trans_eq
    (by rw [integral_const,smul_eq_mul,mul_comm])

end DrumProof.Grid.LowBand
