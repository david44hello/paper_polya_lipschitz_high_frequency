-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.AxialBands
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real
open scoped InnerProductSpace

set_option autoImplicit false

variable {d : ℕ} {e : E d} {S : Set (E d)} {u : E d → ℝ} {J : ℝ}

theorem orient_embed (f : Frame e) (he : ‖e‖ = 1) :
    MeasurableEmbedding (orient f) := by
  apply (orient_continuous f).measurableEmbedding
  intro a b hab
  have h : WithLp.toLp 2 a.swap = WithLp.toLp 2 b.swap := by
    apply (f.join he).injective
    exact hab
  exact congrArg (fun z : WithLp 2 (ℝ × E (d-1)) => z.ofLp.swap) h

theorem orient_restrict (f : Frame e) (he : ‖e‖ = 1) (hJ : 1 ≤ J) :
    MeasurePreserving (orient f) (upperMeasure volume J)
      (volume.restrict (ringCylinder e J)) := by
  have hpre : orient f ⁻¹' ringCylinder e J = upper J ×ˢ univ := by
    ext ξ
    simp only [mem_preimage, ringCylinder, mem_ofPred_eq, orient_transverse f he,
      sq_le_sq₀ (norm_nonneg _) (zero_le_one.trans hJ), mem_prod, upper, mem_univ, and_true]
  rw [upperMeasure, Measure.restrict_prod_eq_prod_univ, ← hpre]
  exact (orient_measure f he).restrict_preimage (ring_meas e J)

theorem ring_output (f : Frame e) (he : ‖e‖ = 1) (hJ : 1 ≤ J)
    (hu : u ∈ testFunctions S) (y : E d) :
    upperOutput volume (normal d) J (axialPhase f) (axialWave f u) y =
      portion (ringCylinder e J) u y := by
  have hm := orient_restrict f he hJ
  have hc : Continuous (fun ξ : E d =>
      (normal d : ℂ) * Complex.exp (↑⟪ξ,y⟫_ℝ * Complex.I) * amplitude u ξ) := by
    exact (continuous_const.mul (by fun_prop)).mul (amplitude_continuous hu)
  have h := integral_map (μ := upperMeasure volume J)
    hm.measurable.aemeasurable hc.aestronglyMeasurable
  rw [hm.map_eq, ← integral_indicator (ring_meas e J)] at h
  unfold upperOutput portion inverse evaluate
  apply congrArg Complex.re
  refine h.symm.trans ?_
  congr 1
  funext ξ
  by_cases hx : ξ ∈ ringCylinder e J <;> simp [hx]

end DrumProof.Grid.Frequency
