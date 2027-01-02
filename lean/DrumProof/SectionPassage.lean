-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.CorrectedPhase
public import DrumProof.KineticDual
public import DrumProof.SectionFamily
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.SectionData
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

open Phase Phase.Channel ProjectionLoss Module

variable {n : ℕ} {ε q r k γ : ℝ} (u : SectionData ε q r k n)
    {V : Type} [AddCommGroup V] [Module ℝ V]

def repairedMetric (hr : 0 < u.ρ) : MetricForm u.U where
  form := (innerₗ u.U).comp (repaired u.U (u.p.metric ε) u.ρ)
  symm := by
    constructor
    intro x y
    change ⟪repaired u.U (u.p.metric ε) u.ρ x,y⟫_ℝ =
      ⟪repaired u.U (u.p.metric ε) u.ρ y,x⟫_ℝ
    rw [repaired_symm u.U (u.p.metric_symm ε) u.ρ x y,real_inner_comm]
  pos := repaired_positive (u.p.metric_nonneg ε) hr

def kineticForm (γ : ℝ) (v : u.U) :=
  ‖v.val‖^2 - ⟪u.p.kinetic ε γ u.N v.val,v.val⟫_ℝ

def potentialForm (v : u.U) := u.p.adjusted ε u.L v.val + k * ‖u.R v.val‖^2

def phaseRate := (Matrix.trace u.metricMatrix).re + (Matrix.trace (correction u.defect)).re

/-- Transfer between two linear traces in the actual finite enlargement.
The correction is the positive part already used in the speed estimate. -/
theorem passage (hc : u.Coordinates γ) (hr : 0 < u.ρ) (he : ε ≤ 1/8)
    (hg : 0 < γ) (hg' : γ ≤ 1/8) {h : ℝ} (hh : 0 < h)
    (x y : V →ₗ[ℝ] u.U) :
    Passage (fun z => ⟪repaired u.U (u.p.metric ε) u.ρ (x z),x z⟫_ℝ)
      (fun z => ⟪repaired u.U (u.p.metric ε) u.ρ (y z),y z⟫_ℝ)
      (fun z => intervalAction (u.kineticForm γ) u.potentialForm h (x z) (y z))
      (h * u.phaseRate) := by
  let A := u.repairedMetric hr
  let M := repaired u.U (u.p.metric ε) u.ρ
  let C := u.p.kinetic ε γ u.N
  let T := u.J.comp M
  have hT (z : u.U) : A.form (T z) z = ⟪u.J (M z),M z⟫_ℝ :=
    repaired_symm u.U (u.p.metric_symm ε) u.ρ (u.J (M z)) z
  have hs := u.p.kinetic_symm ε γ hc.symmetric
  have hu (v) := (u.p.kinetic_bounds u.estimates.eps he hg hg' hc.nonneg u.band v).2
  have hp (z : u.U) (hz : z ≠ 0) : 0 < A.form (T z) z := by
    rw [hT]
    refine inverse_strict u.U C u.J hs hu hc.inverse _ ?_
    intro hm
    have hq : 0 < ⟪M z,z⟫_ℝ := repaired_positive (u.p.metric_nonneg ε) hr z hz
    simp [hm] at hq
  have hk (z w : u.U) : 2 * A.form z w ≤ u.kineticForm γ z + A.form (T w) w := by
    rw [hT]
    change 2 * ⟪M z,w⟫_ℝ ≤ _
    rw [show ⟪M z,w⟫_ℝ = ⟪z,M w⟫_ℝ from repaired_symm u.U (u.p.metric_symm ε) u.ρ z w]
    exact kinetic_dual u.U C u.J hs hu hc.inverse z (M w)
  have hrate : u.phaseRate = LinearMap.trace ℝ u.U T + ∑ i, max (-u.defect.eig i) 0 := by
    rw [phaseRate,metricMatrix_trace,correction,Matrix.trace_diagonal,Complex.re_sum]
    simp [T,M]
  rw [hrate]
  intro S B hS
  refine corrected_passage A T u.defect ?_ hp hk hh x y hS
  intro z
  rw [hT,potentialForm]
  exact sub_sub _ _ _

end DrumProof.Grid.SectionData
