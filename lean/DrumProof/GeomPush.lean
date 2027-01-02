-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.GeomData
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

namespace Geom
open Rough

theorem push {m : ℕ} (hm : 1 ≤ m) {F : Set (E m)} {μ : Measure (E m)} [IsFiniteMeasure μ]
    {C k : ℝ} (hb : SliceBounds F μ C) (hk : 0 < k) :
    ∃ ν : Measure (E m), IsFiniteMeasure ν ∧ SliceBounds (dilateSet k F) ν C ∧
      ∀ A : Set (E m), MeasurableSet A → ν.real A = k^(m-1)*μ.real ((fun y => k • y) ⁻¹' A) := by
  let ν := ENNReal.ofReal (k^(m-1)) • Measure.map (fun y => k • y) μ
  have hν (A : Set (E m)) (hA : MeasurableSet A) :
      ν.real A = k^(m-1)*μ.real ((fun y => k • y) ⁻¹' A) := by
    have h : Measurable (fun y : E m => k • y) := by fun_prop
    unfold ν Measure.real
    rw [smul_apply,smul_eq_mul,Measure.map_apply h hA,
      ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  have hp : k^m = k^(m-1)*k := by rw [← pow_succ,Nat.sub_add_cancel hm]
  refine ⟨ν,Measure.smul_finite _ ENNReal.ofReal_ne_top,⟨?_,?_⟩,hν⟩
  · intro x r hr
    have hpre : (fun y : E m => k • y) ⁻¹' ball x r = ball (k⁻¹ • x) (r/k) := by
      ext y
      have hd := dist_smul₀ k y (k⁻¹ • x)
      rw [smul_inv_smul₀ hk.ne',Real.norm_eq_abs,abs_of_pos hk] at hd
      rw [mem_preimage,mem_ball,mem_ball,hd,lt_div_iff₀' hk]
    have hball : ball x r = dilateSet k (ball (k⁻¹ • x) (r/k)) := by
      rw [← hpre]
      ext y
      change y ∈ ball x r ↔ k • k⁻¹ • y ∈ ball x r
      rw [smul_inv_smul₀ hk.ne']
    rw [hν _ measurableSet_ball,hpre,hball]
    change min (vol (dilateSet k (ball (k⁻¹ • x) (r/k) ∩ F)))
      (vol (dilateSet k (ball (k⁻¹ • x) (r/k) \ F))) ≤ _
    rw [vol_dilateSet hk,vol_dilateSet hk,← mul_min_of_nonneg _ _ (pow_pos hk m).le]
    refine (mul_le_mul_of_nonneg_left (hb.mixed _ _ (div_pos hr hk)) (pow_pos hk m).le).trans_eq ?_
    rw [hp]
    field_simp
  · intro q
    rw [change_dilate hk,hν _ MeasurableSet.univ,preimage_univ]
    refine (mul_le_mul_of_nonneg_left (hb.shift _) (pow_pos hk m).le).trans_eq ?_
    rw [hp,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hk)]
    field_simp

end Geom

end DrumProof.Grid.Frequency
