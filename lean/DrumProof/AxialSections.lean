-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.CylinderSlice
public import DrumProof.AxialInversion
public import DrumProof.CylinderCost
public import DrumProof.IntervalMeasure
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

variable {d : ℕ} {e : E d} {S Z : Set (E d)} {u : E d → ℝ} {J j γ M : ℝ}

def sectionFn (f : Frame e) (u : E d → ℝ) (t : ℝ) (y : E (d-1)) := u (f.point (t,y))

theorem low_axis (hd : 1 ≤ d) (f : Frame e) (he : ‖e‖ = 1) (hu : u ∈ testFunctions S)
    (t : ℝ) (y : E (d-1)) :
    portion (belowCylinder e) u (f.point (t,y)) = low (sectionFn f u t) y := by
  rw [low_portion]
  apply cylinder_slice hd f he hu t (axial_inversion hd f he hu t) (below_meas e)
    measurableSet_ball
  have hz : ∀ᵐ ξ : E (d-1), ξ ∉ sphere 0 1 :=
    ae_iff.mpr (by simpa only [not_not,Set.ofPred_mem_eq] using
      Measure.addHaar_sphere_of_ne_zero (volume : Measure (E (d-1))) 0 one_ne_zero)
  filter_upwards [hz] with ξ hξ
  intro s
  rw [mem_sphere,dist_zero_right] at hξ
  change transverseSq e (orient f (ξ,s)) ≤ 1 ↔ _
  rw [orient_transverse f he,mem_ball_zero_iff]
  change ‖ξ‖^2 ≤ 1 ↔ ‖ξ‖ < 1
  constructor
  · intro h
    exact lt_of_le_of_ne (by nlinarith [norm_nonneg ξ]) hξ
  intro h
  nlinarith [norm_nonneg ξ]

theorem middle_axis (hd : 1 ≤ d) (f : Frame e) (he : ‖e‖ = 1) (hu : u ∈ testFunctions S)
    (t : ℝ) (y : E (d-1)) :
    portion (ringCylinder e (√2)) u (f.point (t,y)) =
      portion (middle (d-1)) (sectionFn f u t) y := by
  apply cylinder_slice hd f he hu t (axial_inversion hd f he hu t) (ring_meas e _)
    (middle_meas _)
  have hs := Measure.addHaar_sphere_of_ne_zero (volume : Measure (E (d-1))) 0
    (by positivity : √(2:ℝ) ≠ 0)
  have hz : ∀ᵐ ξ : E (d-1), ξ ∉ sphere 0 (√2) :=
    ae_iff.mpr (by simpa only [not_not,Set.ofPred_mem_eq] using hs)
  filter_upwards [hz] with ξ hξ
  intro s
  have hn : ‖ξ‖^2 ≠ 2 := by
    intro h
    apply hξ
    rw [mem_sphere,dist_zero_right,← h,sqrt_sq (norm_nonneg _)]
  simp only [ringCylinder,mem_ofPred_eq,middle,orient_transverse f he,
    sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  exact and_congr_right fun _ => ⟨fun h => lt_of_le_of_ne h hn,fun h => h.le⟩

theorem portion_continuous (hu : u ∈ testFunctions S) {A : Set (E d)} (ha : MeasurableSet A) :
    Continuous (portion A u) := inverse_continuous ((amplitude_integrable hu).indicator ha)

theorem portion_square (hu : u ∈ testFunctions S) {A : Set (E d)} (ha : MeasurableSet A)
    (ν : Measure (E d)) [IsFiniteMeasure ν] : Integrable (fun x => portion A u x ^ 2) ν := by
  let g := A.indicator (amplitude u)
  let c := ‖(normal d : ℂ)‖ * ∫ ξ, ‖g ξ‖
  apply (integrable_const (μ := ν) (c^2)).mono_nonneg
    ((portion_continuous hu ha).pow 2).aestronglyMeasurable
    (Eventually.of_forall fun _ => sq_nonneg _)
  filter_upwards with x
  change portion A u x ^ 2 ≤ c ^ 2
  rw [← sq_abs]
  apply pow_le_pow_left₀ (abs_nonneg _)
  change |(∫ ξ, (normal d : ℂ)*Complex.exp (↑⟪ξ,x⟫_ℝ*Complex.I)*g ξ).re| ≤ c
  apply (Complex.abs_re_le_norm _).trans
  apply (norm_integral_le_integral_norm _).trans
  simp only [norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,integral_const_mul,c,le_refl]

end DrumProof.Grid.Frequency
