-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.Boxes
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace Grid
variable {d n : ℕ} {U : Set (E d)}

theorem integral_sq_continuous (μ : Measure (E d)) (L : (Fin n → ℝ) →ₗ[ℝ] (E d → ℝ))
    (hL : ∀ a, MemLp (L a) 2 μ) :
    Continuous (fun a => ∫ x, (L a x)^2 ∂μ) := by
  let T : (Fin n → ℝ) →ₗ[ℝ] Lp ℝ 2 μ :=
    { toFun := fun a => (hL a).toLp (L a)
      map_add' := fun a b => by
        rw [← MemLp.toLp_add (hL a) (hL b)]
        simp
      map_smul' := fun c a => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul c (hL a)]
        simp }
  have h (a) : (∫ x, (L a x)^2 ∂μ) = ‖T a‖^2 := by
    rw [← real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hL a).coeFn_toLp] with x hx
    change L a x ^ 2 = ⟪(hL a).toLp (L a) x,(hL a).toLp (L a) x⟫_ℝ
    rw [hx,Real.inner_apply,sq]
  simp_rw [h]
  exact T.continuous_of_finiteDimensional.norm.pow 2

theorem test_memLp {u : E d → ℝ} (hu : u ∈ testFunctions U) :
    MemLp u 2 (volume : Measure (E d)) :=
  hu.1.continuous.memLp_of_hasCompactSupport hu.2.1

theorem test_square {u : E d → ℝ} (hu : u ∈ testFunctions U) :
    Integrable (fun x => u x ^ 2) :=
  (hu.1.continuous.pow 2).integrable_of_hasCompactSupport
    (show HasCompactSupport (fun x => u x ^ 2) from
      hu.2.1.comp_left (g := fun y : ℝ => y^2) (by simp))

theorem test_partial {u : E d → ℝ} (hu : u ∈ testFunctions U) (i : Fin d) :
    Continuous (pd i u) ∧ HasCompactSupport (pd i u) := by
  exact ⟨(hu.1.continuous_fderiv (by simp)).clm_apply continuous_const,
    hu.2.1.fderiv_apply ℝ (EuclideanSpace.single i 1)⟩

def derivativeMap (L : (Fin n → ℝ) →ₗ[ℝ] (E d → ℝ))
    (hL : ∀ a, L a ∈ testFunctions U) (i : Fin d) :
    (Fin n → ℝ) →ₗ[ℝ] (E d → ℝ) where
  toFun a := pd i (L a)
  map_add' a b := by
    ext x
    rw [map_add,pd,fderiv_add ((hL a).1.differentiable (by simp) x)
      ((hL b).1.differentiable (by simp) x)]
    rfl
  map_smul' c a := by
    ext x
    rw [map_smul,pd,fderiv_const_smul ((hL a).1.differentiable (by simp) x)]
    rfl

theorem energy_continuous (L : (Fin n → ℝ) →ₗ[ℝ] (E d → ℝ))
    (hL : ∀ a, L a ∈ testFunctions U) : Continuous (fun a => energy (L a)) := by
  have hi (a) (i : Fin d) : Integrable (fun x => (pd i (L a) x)^2) := by
    obtain ⟨hc,hk⟩ := test_partial (hL a) i
    have h : HasCompactSupport (fun x => (pd i (L a) x)^2) :=
      hk.comp_left (g := fun y : ℝ => y^2) (by simp)
    exact (hc.pow 2).integrable_of_hasCompactSupport h
  have he (a) : energy (L a) = ∑ i, ∫ x, (pd i (L a) x)^2 := by
    unfold energy gradSq
    rw [integral_finsetSum _ (fun i _ => hi a i)]
  simp_rw [he]
  refine continuous_finsetSum _ fun i _ => ?_
  exact integral_sq_continuous volume (derivativeMap L hL i) (fun a =>
    (test_partial (hL a) i).1.memLp_of_hasCompactSupport (test_partial (hL a) i).2)

def region (L : (Fin n → ℝ) →ₗ[ℝ] (E d → ℝ)) (Z : Set (E d)) (M : ℝ) :=
  {a | energy (L a) < mass (L a) + M * ∫ x in Z, (L a x)^2}

theorem region_open (L : (Fin n → ℝ) →ₗ[ℝ] (E d → ℝ)) (hL : ∀ a, L a ∈ testFunctions U)
    (Z : Set (E d)) (M : ℝ) : IsOpen (region L Z M) := by
  have hi := integral_sq_continuous volume L (fun a => test_memLp (hL a))
  have hj := integral_sq_continuous (volume.restrict Z) L
    (fun a => (test_memLp (hL a)).restrict Z)
  exact isOpen_lt (energy_continuous L hL) (hi.add (continuous_const.mul hj))

theorem region_mono (L : (Fin n → ℝ) →ₗ[ℝ] (E d → ℝ)) (hL : ∀ a, L a ∈ testFunctions U)
    {M : ℝ} (hM : 0 < M) : Monotone (fun Z => region L Z M) := by
  intro Z W hz a ha
  have h := setIntegral_mono_set (μ := volume) (f := fun x => L a x ^ 2)
    (s := Z) (t := W) (test_square (hL a)).integrableOn
    (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun _ hx => hz hx)
  exact lt_of_lt_of_le ha (add_le_add_right (mul_le_mul_of_nonneg_left h hM.le) _)

end Grid
end DrumProof
