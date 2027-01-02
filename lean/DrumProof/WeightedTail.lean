-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.ShellVolume
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open MeasureTheory Set Real Filter Metric
open scoped ENNReal

variable {m : ℕ}

def heightCost (m : ℕ) := max (π*weyl (m+1)) (shellPrice m)

theorem height_nonneg (m : ℕ) : 0 ≤ heightCost m :=
  (shellPrice_nonneg m).trans (le_max_right _ _)

def height (y : E m) := min 1 (√‖y‖)

theorem height_bound (hm : 1 ≤ m) (y : E m) :
    lossWindow y ≤ heightCost m * height y ^ 3 := by
  unfold height
  rcases le_total 1 (√‖y‖) with h|h
  · rw [min_eq_left h,one_pow,mul_one]
    exact (window_bound y).2.trans (le_max_left _ _)
  rw [min_eq_right h,pow_succ,sq_sqrt (norm_nonneg _)]
  exact (window_small hm y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

def tailWeight (t : ℝ) (y : E m) :=
  if t ≤ √‖y‖ then 3*t^2 else 0

theorem weighted_integral (y : E m) :
    (∫ t in Ioc (0:ℝ) 1, tailWeight t y) = height y ^ 3 := by
  have he : (fun t => tailWeight t y) = (Iic (√‖y‖)).indicator (fun t => 3*t^2) := by
    funext t
    simp [tailWeight,indicator]
  have hh : Iic (√‖y‖) ∩ Ioc 0 1 = Ioc 0 (height y) := by
    ext t
    simp [height,le_min_iff]
    tauto
  rw [he,integral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,
    hh,integral_const_mul,← intervalIntegral.integral_of_le
      (show 0 ≤ height y from le_min zero_le_one (sqrt_nonneg _)),integral_pow]
  norm_num
  ring

theorem weighted_bound (t : ℝ) (y : E m) :
    0 ≤ tailWeight t y ∧ tailWeight t y ≤ 3*t^2 := by
  unfold tailWeight
  split <;> constructor <;> first | exact le_rfl | positivity

theorem weighted_meas (m : ℕ) : Measurable (fun p : ℝ × E m => tailWeight p.1 p.2) :=
  Measurable.ite (measurableSet_le measurable_fst (by fun_prop)) (by fun_prop) measurable_const

def exterior (m : ℕ) (r : ℝ) := {y : E m | r ≤ ‖y‖}

theorem exterior_meas (m : ℕ) (r : ℝ) : MeasurableSet (exterior m r) :=
  measurableSet_le measurable_const measurable_norm

theorem weighted_identity (g : E m → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ y, tailWeight t y * g y) = 3*t^2 * ∫ y in exterior m (t^2), g y := by
  rw [← integral_indicator (exterior_meas m _),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  unfold tailWeight
  simp only [Real.le_sqrt ht (norm_nonneg _)]
  by_cases h : t^2 ≤ ‖y‖
  · rw [ite_eq_left h,indicator_of_mem (show y ∈ exterior m (t^2) from h)]
  rw [ite_eq_right h,indicator_of_notMem (show y ∉ exterior m (t^2) from h),zero_mul,mul_zero]

theorem weighted_tail {g : E m → ℝ} (hi : Integrable g) (hn : ∀ y, 0 ≤ g y)
    {C : ℝ} (ht : ∀ r, 0 < r → r ≤ 1 → r * (∫ y in exterior m r, g y) ≤ C) :
    Integrable (fun y => height y ^ 3 * g y) ∧
      (∫ y, height y ^ 3 * g y) ≤ 3*C := by
  let ν := volume.restrict (Ioc (0:ℝ) 1)
  let F := fun p : ℝ × E m => tailWeight p.1 p.2 * g p.2
  have h₀ : Integrable (fun t => 3*t^2) ν :=
    (show Continuous (fun t : ℝ => 3*t^2) by fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hj : Integrable F (ν.prod volume) := by
    apply (h₀.mul_prod hi).mono_nonneg
    · exact (weighted_meas m).aestronglyMeasurable.mul
        (hi.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    · exact Eventually.of_forall fun _ => mul_nonneg (weighted_bound _ _).1 (hn _)
    exact Eventually.of_forall fun _ => mul_le_mul_of_nonneg_right (weighted_bound _ _).2 (hn _)
  have h₁ := hj.integral_prod_right
  have h₂ := (integral_prod_symm F hj).symm.trans (integral_prod F hj)
  have he y : (∫ t, F (t,y) ∂ν) = height y ^ 3 * g y := by
    dsimp only [F,ν]
    rw [integral_mul_const,weighted_integral]
  simp_rw [he] at h₁ h₂
  refine ⟨h₁,h₂.trans_le ?_⟩
  have hm : IsFiniteMeasure ν := by unfold ν; infer_instance
  apply (integral_mono_ae hj.integral_prod_left (integrable_const (3*C)) ?_).trans_eq
  · unfold ν
    rw [setIntegral_const,volume_real_Ioc_of_le zero_le_one,sub_zero,one_smul]
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := 1))]
    with t ht'
  change (∫ y, tailWeight t y * g y) ≤ 3*C
  rw [weighted_identity g ht'.1.le,mul_assoc]
  exact mul_le_mul_of_nonneg_left (ht _ (sq_pos_of_pos ht'.1) (by nlinarith [ht'.1,ht'.2])) (by norm_num)

theorem leak_of_tail (hm : 1 ≤ m) {S : Set (E m)} (hS : MeasurableSet S)
    (hf : volume S ≠ ⊤) {C : ℝ} (J : ℝ)
    (ht : ∀ r, 0 < r → r ≤ 1 → r * (∫ y in exterior m r, power S y) ≤ C) :
    LowBand.TraceBound ⊤ LinearMap.id ((upperMap J m).comp (sectionMetric hS).leak)
      (heightCost m * (3*C)) := by
  obtain ⟨hi,h⟩ := weighted_tail (power_integrable hS hf).1 (fun _ => sq_nonneg _) ht
  obtain ⟨hs,hh,he⟩ := leak_integral hS hf J
  refine upper_leak hS hf J hs (he.trans ?_)
  apply (integral_mono hh (hi.const_mul (heightCost m)) ?_).trans
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left h (height_nonneg _)
  intro y
  dsimp only
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (height_bound hm _) (sq_nonneg _)

end DrumProof.Grid.Frequency
