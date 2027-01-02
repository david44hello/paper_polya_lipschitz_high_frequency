-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.SurfaceEight
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.LongSlab
open Set MeasureTheory Filter Metric
open scoped ENNReal Topology

set_option autoImplicit false

variable {d : ℕ} {U : Set (E d)}

/-- Contracting toward the centre of a ball of radius greater than r
places the image in the open inner layer at depth t. -/
private theorem inner_copy (hU : Body U) {r t : ℝ} (ht : 0 < t) (htr : t < r)
    (hr : r < inradius U) :
    ∃ V : Set (E d), Body V ∧ V ⊆ innerLayer U t ∧
      surface V = ((r-t)/r)^(d-1) * surface U := by
  obtain ⟨c,s,hs,hb⟩ := (hU.inner (ht.trans htr) hr).2.1
  let a := (r-t)/r
  let b := t/r
  have hr' := ht.trans htr
  have ha : 0 < a := div_pos (sub_pos.mpr htr) hr'
  have hb' : 0 < b := div_pos ht hr'
  have hab : a+b = 1 := by unfold a b; field_simp; ring
  let H := AffineMap.homothety c a
  have hsub : H '' U ⊆ innerLayer U t := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨b*s, ?_, ?_⟩
    · have : b*r = t := div_mul_cancel₀ _ hr'.ne'
      exact this ▸ (mul_lt_mul_of_pos_left hs hb')
    intro z hz
    let y := b⁻¹ • (z - H x) + c
    have hy : y ∈ ball c s := by
      rw [mem_ball,dist_eq_norm] at hz
      rw [mem_ball,dist_eq_norm,show y-c = b⁻¹ • (z - H x) by simp [y],
        norm_smul, Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_lt_iff₀ hb']
      exact hz
    have he : a • x + b • y = z := by
      unfold y
      rw [smul_add, smul_inv_smul₀ hb'.ne']
      have he : H x = a • x + b • c := by
        unfold H
        rw [AffineMap.homothety_apply,vsub_eq_sub,vadd_eq_add,
          show b = 1 - a by linarith only [hab]]
        module
      rw [he]
      abel
    exact he ▸ hU.2.2.2 hx (hb hy) ha.le hb'.le hab
  let F := ((Homeomorph.subRight c).trans (Homeomorph.smulOfNeZero a ha.ne')).trans
    (Homeomorph.addRight c)
  have hf : frontier (H '' U) = H '' frontier U := (F.image_frontier U).symm
  refine ⟨H '' U,⟨F.isOpenMap _ hU.1,hU.2.1.image _,
    hU.2.2.1.subset (hsub.trans (innerLayer_subset ht.le)),hU.2.2.2.affine_image H⟩,hsub,?_⟩
  unfold surface
  rw [hf]
  unfold H
  rw [hausdorffMeasure_homothety_image (Nat.cast_nonneg _) c ha.ne',
    NNReal.rpow_natCast, ENNReal.toReal_smul, NNReal.smul_def, NNReal.coe_pow,
    coe_nnNorm,Real.norm_eq_abs,abs_of_pos ha,smul_eq_mul,mul_left_comm]

private theorem inner_surface (hm : SurfaceMono d) (hU : Body U) {t : ℝ}
    (ht : 0 < t) (hr : t < inradius U) :
    ((inradius U - t)/inradius U)^(d-1) * surface U ≤ surface (innerLayer U t) := by
  have hi : 0 < inradius U := ht.trans hr
  have hc : ContinuousAt (fun r : ℝ => ((r - t)/r)^(d-1) * surface U) (inradius U) := by
    fun_prop (disch := positivity)
  apply le_of_tendsto (hc.continuousWithinAt (s := Iio (inradius U)))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hr)] with r hr' ht'
  obtain ⟨V,hV,hs,he⟩ := inner_copy hU ht ht' hr'
  exact he.ge.trans (hm _ _ hV (hU.inner ht hr) hs)

private theorem inner_power_integral {r : ℝ} (hr : 0 < r) (hd : 1 ≤ d) :
    (∫ t in Ioo (0:ℝ) r, ((r-t)/r)^(d-1)) = r/d := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.le]
  simp_rw [div_pow]
  rw [intervalIntegral.integral_div,intervalIntegral.integral_comp_sub_left
    (fun t : ℝ => t^(d-1)) r,sub_self,sub_zero,integral_pow,Nat.sub_add_cancel hd,
    zero_pow (by omega : d ≠ 0),sub_zero,← Nat.cast_one (R := ℝ),← Nat.cast_add,
    Nat.sub_add_cancel hd]
  have hpow : r^d = r^(d-1)*r := by rw [← pow_succ,Nat.sub_add_cancel hd]
  rw [hpow]
  field_simp

/-- Integrate the areas of contracted copies inside the inner layers.
This uses only convex surface monotonicity and distance coarea. -/
theorem inball_from_layers (hd : 1 ≤ d) (hm : SurfaceMono d) (hc : DistanceCoarea d) :
    InballArea d := by
  intro U hU
  have hr := hU.inradius_pos hd
  have hi : IntegrableOn (fun t => surface (innerLayer U t)) (Ioo (0:ℝ) (inradius U)) := by
    by_contra hn
    exact hU.drum.vol_pos.ne' ((hc U hU).trans (integral_undef hn))
  have hf : Continuous (fun t : ℝ => ((inradius U-t)/inradius U)^(d-1) * surface U) := by
    fun_prop
  have h : inradius U / d * surface U ≤ vol U := by
    rw [hc U hU,← inner_power_integral hr hd,← integral_mul_const]
    refine integral_mono_ae (hf.integrableOn_Icc.mono_set Ioo_subset_Icc_self) hi ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact inner_surface hm hU ht.1 ht.2
  rwa [div_mul_eq_mul_div,div_le_iff₀' (by positivity : (0:ℝ) < d)] at h

theorem inball_from_parallel (hd : 1 ≤ d) (hm : SurfaceMono d) (hc : ParallelCoarea d) :
    InballArea d :=
  inball_from_layers hd hm (distance_of_parallel hd hc)

end DrumProof.LongSlab
