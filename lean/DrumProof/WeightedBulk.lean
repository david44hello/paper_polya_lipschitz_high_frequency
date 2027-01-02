-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.WeightedModes
public import DrumProof.OccupiedLoss
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace

variable {m : ℕ}

private theorem energy_ball_iff {a : ℝ} (_ha : 0 ≤ a) (ξ : E m) :
    kin ξ < a ↔ ξ ∈ ball (0 : E m) (√a / (2*π)) := by
  rw [mem_ball_zero_iff,lt_div_iff₀ (by positivity),mul_comm ‖ξ‖,
    Real.lt_sqrt (by positivity)]
  rfl

private theorem energy_ball_volume (hm : 1 ≤ m) {a : ℝ} (_ha : 0 ≤ a) :
    vol (ball (0 : E m) (√a / (2*π))) = weyl m * √a^m := by
  rw [Slice.ball_volume hm (by positivity),div_pow,weyl]
  ring

private def layerWeight (p : ℝ × E m) : ℝ :=
  (1 - p.1) * (if kin p.2 < 1-p.1^2 then 1 else 0)

private theorem layerWeight_integrable (m : ℕ) :
    Integrable (layerWeight (m := m)) ((volume.restrict (Ioo 0 1)).prod volume) := by
  let B := ball (0 : E m) (√(1:ℝ) / (2*π))
  let A := {p : ℝ × E m | kin p.2 < 1 - p.1^2}
  have hA : MeasurableSet A :=
    measurableSet_lt (by unfold kin; fun_prop) (by fun_prop)
  have hb : Integrable (B.indicator (fun _ => (1:ℝ))) :=
    (integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball
  have hi : IntegrableOn (fun t : ℝ => 1-t) (Ioo 0 1) :=
    ((continuous_const.sub continuous_id).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ioo_subset_Icc_self
  refine ((hi.mul_prod hb).indicator hA).congr (Eventually.of_forall fun p => ?_)
  by_cases h : kin p.2 < 1-p.1^2
  · have hB : p.2 ∈ B := (energy_ball_iff zero_le_one p.2).mp
      (h.trans_le (sub_le_self _ (sq_nonneg _)))
    rw [indicator_of_mem (show p ∈ A from h)]
    simp only [indicator_of_mem hB,layerWeight,ite_eq_left h]
  rw [indicator_of_notMem (show p ∉ A from h)]
  simp only [layerWeight,ite_eq_right h,mul_zero]

/-- Integrate the phase volume with the same nonnegative weight as
the finite spectrum. The two bulk constants have the same normalization. -/
theorem weighted_bulk (hm : 1 ≤ m) :
    IntegrableOn (fun t : ℝ => (1-t)*(weyl m*√(1-t^2)^m)) (Ioo 0 1) ∧
    (∫ t in Ioo (0:ℝ) 1, (1-t)*(weyl m*√(1-t^2)^m)) = π*weyl (m+1)-firstBulk m/2 := by
  have hi := layerWeight_integrable m
  have ht : (fun t : ℝ => ∫ ξ : E m, layerWeight (t,ξ)) =ᵐ[volume.restrict (Ioo 0 1)]
      (fun t => (1-t)*(weyl m*√(1-t^2)^m)) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0:ℝ)) (b := 1))]
      with t ht
    have h : 0 ≤ 1-t^2 := by nlinarith [ht.1,ht.2]
    let B := ball (0 : E m) (√(1-t^2)/(2*π))
    have he : (fun ξ : E m => layerWeight (t,ξ)) = B.indicator (fun _ => 1-t) := by
      funext ξ
      have hξ : kin ξ < 1-t^2 ↔ ξ ∈ B := energy_ball_iff h ξ
      by_cases hx : ξ ∈ B
      · rw [indicator_of_mem hx]
        simp only [layerWeight,ite_eq_left (hξ.mpr hx),mul_one]
      rw [indicator_of_notMem hx]
      simp only [layerWeight,ite_eq_right (mt hξ.mp hx),mul_zero]
    rw [he,integral_indicator measurableSet_ball,setIntegral_const,smul_eq_mul,mul_comm]
    exact congrArg ((1-t) * ·) (energy_ball_volume hm h)
  have hx (ξ : E m) : (∫ t in Ioo (0:ℝ) 1, layerWeight (t,ξ)) =
      f (kin ξ) - max (1-kin ξ) 0 / 2 :=
    Barrier.weighted_mode (a := kin ξ) (sq_nonneg _)
  refine ⟨hi.integral_prod_left.congr ht,?_⟩
  rw [← integral_congr_ae ht,← integral_prod _ hi,integral_prod_symm _ hi]
  simp_rw [hx]
  rw [integral_sub (phase_integral m).1 ((firstBulk_integrable m).div_const _),
    integral_div,(phase_integral m).2,firstBulk]

end DrumProof.Grid.Frequency
