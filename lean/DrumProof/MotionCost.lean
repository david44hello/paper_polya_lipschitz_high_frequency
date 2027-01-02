-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.IndicatorTail
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open MeasureTheory Set Filter Real Metric
open scoped ENNReal InnerProductSpace FourierTransform

variable {m : ℕ} {S : Set (E m)} {P V T r : ℝ}

def Motion (S : Set (E m)) (P V : ℝ) :=
  ∀ t : ℝ, 0 ≤ t → ∀ j : Fin m, change S (t • EuclideanSpace.single j 1) ≤ t*P + V

def testPower (S : Set (E m)) (x : ℝ × E m) := sweep x.1 x.2 * power S x.2

theorem test_integrable (hS : MeasurableSet S) (hf : volume S ≠ ⊤) (T : ℝ) :
    Integrable (testPower S) ((volume.restrict (Ioc 0 T)).prod volume) := by
  have h := spectrum_continuous hS hf
  have hi : IntegrableOn (fun _ => m * (4:ℝ)) (Ioc 0 T) :=
    integrableOn_const (by simp : volume (Ioc 0 T) ≠ ⊤)
  apply (Integrable.mul_prod hi (power_integrable hS hf).1).mono_nonneg
  · apply Continuous.aestronglyMeasurable
    unfold testPower sweep swing power
    fun_prop
  · exact Eventually.of_forall fun _ => mul_nonneg (sweep_nonneg _ _) (sq_nonneg _)
  exact Eventually.of_forall fun _ =>
    mul_le_mul_of_nonneg_right (sweep_upper _ _) (sq_nonneg _)

theorem motion_upper (hS : MeasurableSet S) (hf : volume S ≠ ⊤)
    (h : Motion S P V) (hp : 0 ≤ P) (ht : 0 < T) :
    (∫ t in Ioc (0:ℝ) T, ∫ ξ, testPower S (t,ξ)) ≤ T*(m*(T*P+V)) := by
  have hi := (test_integrable hS hf T).integral_prod_left
  have hc : IntegrableOn (fun _ => m*(T*P+V)) (Ioc (0:ℝ) T) :=
    integrableOn_const (by simp : volume (Ioc 0 T) ≠ ⊤)
  apply (setIntegral_mono_on hi hc measurableSet_Ioc ?_).trans_eq
  · rw [setIntegral_const,volume_real_Ioc_of_le ht.le,sub_zero,smul_eq_mul]
  intro t ht'
  change (∫ ξ, (∑ j, swing (ξ j) t) * power S ξ) ≤ m*(T*P+V)
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ (fun j _ => (change_power hS hf j t).1)]
  have hh j := (change_power hS hf j t).2.trans_le ((h t ht'.1.le j).trans
    (add_le_add (mul_le_mul_of_nonneg_right ht'.2 hp) (le_refl V)))
  simpa only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin] using (Finset.sum_le_sum (s := Finset.univ) (fun j _ => hh j))

theorem motion_lower (hS : MeasurableSet S) (hf : volume S ≠ ⊤)
    (hm : 1 ≤ m) (ht : 0 < T) (hr : m ≤ T*r) :
    T*(∫ y in exterior m r, power S y) ≤ ∫ y, ∫ t in Ioc (0:ℝ) T, testPower S (t,y) := by
  rw [← integral_indicator (exterior_meas m r),← integral_const_mul]
  refine integral_mono (((power_integrable hS hf).1.indicator
    (exterior_meas m r)).const_mul T) (test_integrable hS hf T).integral_prod_right ?_
  intro y
  change T*(exterior m r).indicator (power S) y ≤ ∫ t in Ioc (0:ℝ) T, sweep t y * power S y
  rw [integral_mul_const]
  by_cases hy : y ∈ exterior m r
  · rw [indicator_of_mem hy]
    exact mul_le_mul_of_nonneg_right (sweep_lower hm ht
      (hr.trans (mul_le_mul_of_nonneg_left hy ht.le))) (sq_nonneg _)
  rw [indicator_of_notMem hy,mul_zero]
  exact mul_nonneg (integral_nonneg fun _ => sweep_nonneg _ _) (sq_nonneg _)

theorem motion_tail (hS : MeasurableSet S) (hf : volume S ≠ ⊤) (hm : 1 ≤ m)
    (h : Motion S P V) (hp : 0 ≤ P) (hv : 0 ≤ V) (hr : 0 < r) (hu : r ≤ 1) :
    r * (∫ y in exterior m r, power S y) ≤ m * (m*P+V) := by
  let T := (m:ℝ)/r
  have hm' : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have ht : 0 < T := div_pos hm' hr
  have he : T * r = m := div_mul_cancel₀ _ hr.ne'
  have hh := motion_lower hS hf hm ht he.ge
  have hi := test_integrable hS hf T
  have hh' := hh.trans_eq ((integral_prod_symm _ hi).symm.trans (integral_prod _ hi))
  have hs := le_of_mul_le_mul_left (hh'.trans (motion_upper hS hf h hp ht)) ht
  apply (mul_le_mul_of_nonneg_left hs hr.le).trans
  linarith only [congrArg (fun a => a*m*P) he,
    mul_le_mul_of_nonneg_right hu (mul_nonneg hm'.le hv)]

/-- The upper-band trace cost depends on motion in the coordinate directions
and the exceptional volume. The bound is uniform in J. -/
theorem motion_leak (hS : MeasurableSet S) (hf : volume S ≠ ⊤) (hm : 1 ≤ m)
    (h : Motion S P V) (hp : 0 ≤ P) (hv : 0 ≤ V) (J : ℝ) :
    LowBand.TraceBound ⊤ LinearMap.id ((upperMap J m).comp (sectionMetric hS).leak)
      (heightCost m * (3*(m*(m*P+V)))) :=
  leak_of_tail hm hS hf J fun _ => motion_tail hS hf hm h hp hv

end DrumProof.Grid.Frequency
