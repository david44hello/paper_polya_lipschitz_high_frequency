-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.SectionPlancherel
public import DrumProof.UpperMetric
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

variable {d : ℕ} {S : Set (E d)} {u : E d → ℝ} {e : E d}

theorem transverseSq_nonneg (he : ‖e‖ = 1) (ξ : E d) : 0 ≤ transverseSq e ξ := by
  have h := abs_real_inner_le_norm ξ e
  rw [he,mul_one] at h
  have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hs
  exact sub_nonneg.mpr hs

/-- The full gradient splits into the transverse gradient energy and
the mass of the derivative in the unit axial direction. -/
theorem section_energy (hd : 1 ≤ d) (f : Frame e) (he : ‖e‖ = 1)
    (hu : u ∈ testFunctions S) :
    Integrable (fun t => energy (sectionFn f u t)) ∧
    (∫ t, energy (sectionFn f u t)) + (∫ t, mass (sectionFn f (along e u) t)) = energy u := by
  let b := fun r : ℝ => max r 0
  have hi : Integrable (fun ξ => b (transverseSq e ξ) * ‖amplitude u ξ‖^2) := by
    have h := (amplitude_energy hu).1.sub (axial_integrable he hu)
    apply h.congr
    filter_upwards with ξ
    simp only [Pi.sub_apply,b,max_eq_left (transverseSq_nonneg he ξ)]
    rw [transverseSq,sub_mul]
  have h (t : ℝ) : energy (sectionFn f u t) = multiplier b (sectionFn f u t) := by
    rw [← (amplitude_energy (section_test_fn f hu t)).2]
    simp only [multiplier,b,max_eq_left (sq_nonneg _)]
  obtain ⟨ht,hf⟩ := fiber_integral hd f he hu b (by unfold b; fun_prop)
    (fun _ => le_max_right _ _) hi
  simp_rw [h]
  refine ⟨ht,?_⟩
  have hd' := along_test e hu
  rw [hf,(section_mass f he hd').2,← (amplitude_mass hd').2,
    ← (amplitude_energy hu).2,← integral_add hi (amplitude_mass hd').1.norm.integrable_sq]
  apply integral_congr_ae
  filter_upwards with ξ
  simp only [b,max_eq_left (transverseSq_nonneg he ξ),along_spectrum e hu]
  unfold transverseSq
  ring

def bandWeight (J r : ℝ) : ℝ := (Ioc 1 (J^2)).indicator (fun _ => (1:ℝ)) r

theorem bandWeight_meas (J : ℝ) : Measurable (bandWeight J) :=
  measurable_const.indicator measurableSet_Ioc

theorem bandWeight_apply (J : ℝ) (e ξ : E d) (a : E d → ℝ) :
    bandWeight J (transverseSq e ξ) * a ξ = (ringCylinder e J).indicator a ξ := by
  have heq : transverseSq e ξ ∈ Ioc 1 (J^2) ↔ ξ ∈ ringCylinder e J := Iff.rfl
  by_cases h : ξ ∈ ringCylinder e J
  · rw [bandWeight,indicator_of_mem (heq.mpr h),indicator_of_mem h,one_mul]
  rw [bandWeight,indicator_of_notMem (mt heq.mp h),indicator_of_notMem h,zero_mul]

theorem section_axial_kinetic (hd : 1 ≤ d) (f : Frame e) (he : ‖e‖ = 1)
    (hu : u ∈ testFunctions S) (J : ℝ) :
    Integrable (fun t => multiplier (bandWeight J) (sectionFn f (along e u) t)) ∧
    (∫ t, multiplier (bandWeight J) (sectionFn f (along e u) t)) = axialKinetic e J u := by
  have heq : (fun ξ => bandWeight J (transverseSq e ξ) * ‖amplitude (along e u) ξ‖^2) =
      (ringCylinder e J).indicator (fun ξ => ⟪ξ,e⟫_ℝ^2 * ‖amplitude u ξ‖^2) := by
    funext ξ
    rw [along_spectrum e hu]
    exact bandWeight_apply J e ξ (fun z => ⟪z,e⟫_ℝ^2 * ‖amplitude u z‖^2)
  have hi := (axial_integrable he hu).indicator (ring_meas e J)
  have hp (r) : 0 ≤ bandWeight J r := indicator_nonneg (fun _ _ => zero_le_one) r
  have h := fiber_integral hd f he (along_test e hu) _ (bandWeight_meas J) hp
    (heq.symm ▸ hi)
  rwa [heq,integral_indicator (ring_meas e J)] at h

/-- The energy before packet and potential terms, written as a sum
of the transverse symbols at each height. -/
def sliceDensity (f : Frame e) (γ J : ℝ) (u : E d → ℝ) (t : ℝ) :=
  let v := sectionFn f u t
  let w := sectionFn f (along e u) t
  energy v + mass w - mass v - γ * (multiplier (bandWeight J) w + multiplier high v)

theorem density_energy (hd : 1 ≤ d) (f : Frame e) (he : ‖e‖ = 1)
    (hu : u ∈ testFunctions S) (γ J : ℝ) :
    Integrable (sliceDensity f γ J u) ∧
    (∫ t, sliceDensity f γ J u t) =
      energy u - mass u - γ * (axialKinetic e J u + transverseExcess e u) := by
  obtain ⟨ha,ha'⟩ := section_energy hd f he hu
  have hb := (section_mass f he (along_test e hu)).1
  obtain ⟨hc,hc'⟩ := section_mass f he hu
  obtain ⟨hk,hk'⟩ := section_axial_kinetic hd f he hu J
  obtain ⟨hf,hf'⟩ := section_excess hd f he hu
  refine ⟨((ha.add hb).sub hc).sub ((hk.add hf).const_mul γ),?_⟩
  have h := integral_sub ((ha.add hb).sub hc) ((hk.add hf).const_mul γ)
  have h₀ := integral_sub (ha.add hb) hc
  simp only [Pi.add_apply,integral_add ha hb,ha',hc'] at h₀
  simpa only [Pi.add_apply,Pi.sub_apply,sliceDensity,h₀,
    integral_const_mul,integral_add hk hf,hk',hf'] using h

end DrumProof.Grid.Frequency
