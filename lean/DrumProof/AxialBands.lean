-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.ThreeBands
public import DrumProof.Frame
public import DrumProof.JointRestriction
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

variable {d : ℕ} {e : E d} (f : Frame e)

def transverseSq (e ξ : E d) := ‖ξ‖^2 - ⟪ξ,e⟫_ℝ^2

def belowCylinder (e : E d) := {ξ | transverseSq e ξ ≤ 1}
def ringCylinder (e : E d) (J : ℝ) :=
  {ξ | 1 < transverseSq e ξ ∧ transverseSq e ξ ≤ J^2}
def beyondCylinder (e : E d) (J : ℝ) := {ξ | J^2 < transverseSq e ξ}

def orient (ξ : E (d-1) × ℝ) := f.point (ξ.2,ξ.1)
def axialPhase (y : E d) (ξ : E (d-1) × ℝ) := ⟪orient f ξ,y⟫_ℝ
def axialWave (u : E d → ℝ) (ξ : E (d-1) × ℝ) := amplitude u (orient f ξ)

theorem transverseSq_continuous (e : E d) : Continuous (transverseSq e) := by
  unfold transverseSq
  fun_prop

theorem below_meas (e : E d) : MeasurableSet (belowCylinder e) :=
  measurableSet_le (transverseSq_continuous e).measurable measurable_const

theorem ring_meas (e : E d) (J : ℝ) : MeasurableSet (ringCylinder e J) :=
  (measurableSet_lt measurable_const (transverseSq_continuous e).measurable).inter
    (measurableSet_le (transverseSq_continuous e).measurable measurable_const)

theorem beyond_meas (e : E d) (J : ℝ) : MeasurableSet (beyondCylinder e J) :=
  measurableSet_lt measurable_const (transverseSq_continuous e).measurable

theorem orient_continuous : Continuous (orient f) := f.continuous_point.comp continuous_swap

theorem orient_measure (he : ‖e‖ = 1) :
    MeasurePreserving (orient f) (volume.prod volume) volume := by
  exact (f.measure_preserving he).comp (Measure.measurePreserving_swap (μ := volume) (ν := volume))

theorem orient_norm (he : ‖e‖ = 1) (ξ : E (d-1) × ℝ) :
    ‖orient f ξ‖^2 = ξ.2^2 + ‖ξ.1‖^2 := by
  unfold orient Frame.point
  rw [norm_add_sq_real,norm_smul,Real.norm_eq_abs,he,mul_one,sq_abs,real_inner_smul_left,
    real_inner_comm,f.orthogonal,mul_zero,mul_zero,add_zero,f.trans.norm_map]

theorem orient_transverse (he : ‖e‖ = 1) (ξ : E (d-1) × ℝ) :
    transverseSq e (orient f ξ) = ‖ξ.1‖^2 := by
  rw [transverseSq,orient_norm f he]
  unfold orient Frame.point
  rw [inner_add_left,real_inner_smul_left,f.orthogonal,real_inner_self_eq_norm_sq,he]
  ring

theorem axial_phase (he : ‖e‖ = 1) (t : ℝ) (y : E (d-1)) (ξ : E (d-1) × ℝ) :
    axialPhase f (f.point (t,y)) ξ = ξ.2*t + ⟪ξ.1,y⟫_ℝ := by
  unfold axialPhase orient Frame.point
  have h₀ : ⟪e,f.trans y⟫_ℝ = 0 := by rw [real_inner_comm,f.orthogonal]
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq,he,f.orthogonal,f.trans.inner_map_map,h₀]
  ring

end DrumProof.Grid.Frequency
