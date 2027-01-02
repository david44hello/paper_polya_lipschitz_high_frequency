-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.BandWeight
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open MeasureTheory Set Real LowBand Filter
open scoped ENNReal

variable {V Y H F W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [Nontrivial V] {μ : Measure V} [μ.IsAddHaarMeasure]
    [MeasurableSpace Y] [TopologicalSpace Y] [OpensMeasurableSpace Y] [FirstCountableTopology Y]
    {ν : Measure Y} [IsFiniteMeasure ν]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {domain : Submodule ℝ H} {P : H →ₗ[ℝ] F} {R : H →ₗ[ℝ] W} {J : ℝ}

def upperMeasure (μ : Measure V) (J : ℝ) := (μ.restrict (upper J)).prod (volume : Measure ℝ)
def joint (p : V × ℝ) := p.2^2+(‖p.1‖^2-1)
def upperCost (μ : Measure V) (c J : ℝ) :=
  c^2 * (π * ∫ x in upper J, (√(‖x‖^2-1))⁻¹ ∂μ)

theorem joint_trace (c : ℝ) (hj : 1 ≤ J) {g : H →ₗ[ℝ] (V × ℝ) → ℂ}
    {θ : Y → V × ℝ → ℝ} (ht : ∀ y, Measurable (θ y)) (hc : ∀ t, Continuous (fun y => θ y t))
    (hg : ∀ v ∈ domain, AEStronglyMeasurable (g v) (upperMeasure μ J))
    (hi : ∀ v ∈ domain, Integrable (fun t => joint t * ‖g v t‖^2) (upperMeasure μ J))
    (hb : ∀ v ∈ domain, (∫ t, joint t * ‖g v t‖^2 ∂upperMeasure μ J) ≤ ‖P v‖^2)
    (he : ∀ v ∈ domain, ‖R v‖^2 = ∫ y, evaluate (upperMeasure μ J) c θ (g v) y ^ 2 ∂ν) :
    TraceBound domain P R (upperCost μ c J * ν.real univ) := by
  have hs : ∀ᵐ t ∂upperMeasure μ J, 0 < joint t := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem (μ := μ) (upper_measurable J))] with t ht
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sub_pos.mpr ht.1)
  obtain ⟨hk,hv⟩ := upper_kernel μ hj
  unfold upperCost
  rw [← hv]
  exact restriction_trace c hs (by fun_prop) hk ht hc hg hi hb he

def boundedCost (μ : Measure V) (c J : ℝ) :=
  c^2 * ∫ x in finiteBand J, (weight (‖x‖^2))⁻¹ ∂μ

/-- For J = 1 this uses only the lower band and gives the potential
restriction. For J ≥ 2 it includes both finite bands of the openings. -/
theorem bounded_trace (c : ℝ) (hj : 1 ≤ J) {g : H →ₗ[ℝ] V → ℂ}
    {θ : Y → V → ℝ} (ht : ∀ y, Measurable (θ y)) (hc : ∀ t, Continuous (fun y => θ y t))
    (hg : ∀ v ∈ domain, AEStronglyMeasurable (g v) (μ.restrict (finiteBand J)))
    (hi : ∀ v ∈ domain, IntegrableOn (fun t => weight (‖t‖^2) * ‖g v t‖^2) (finiteBand J) μ)
    (hb : ∀ v ∈ domain, (∫ t in finiteBand J, weight (‖t‖^2) * ‖g v t‖^2 ∂μ) ≤ ‖P v‖^2)
    (he : ∀ v ∈ domain, ‖R v‖^2 =
      ∫ y, evaluate (μ.restrict (finiteBand J)) c θ (g v) y ^ 2 ∂ν) :
    TraceBound domain P R (boundedCost μ c J * ν.real univ) := by
  have hs : ∀ᵐ t ∂μ.restrict (finiteBand J), 0 < weight (‖t‖^2) := by
    filter_upwards [ae_restrict_mem (finite_measurable J)] with t ht
    unfold weight f high
    rcases ht with hl | hr
    · exact add_pos_of_pos_of_nonneg (sqrt_pos.mpr (lt_max_of_lt_left (by nlinarith [norm_nonneg t])))
        (le_max_right _ _)
    exact add_pos_of_nonneg_of_pos (sqrt_nonneg _) (lt_max_of_lt_left (by linarith [hr.1]))
  exact restriction_trace c hs (by unfold weight high f; fun_prop)
    (finite_integral μ hj) ht hc hg hi hb he

end DrumProof.Grid.Frequency
