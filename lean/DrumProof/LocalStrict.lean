-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.LocalWindow
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

namespace Local
variable {m : ℕ} {D E₀ : Set (E m)}

private theorem mask_pair (hD : MeasurableSet D) (u v : RealSpace m) :
    ⟪u,mask hD v⟫_ℝ = ⟪mask hD u,mask hD v⟫_ℝ := by
  rw [← sub_eq_zero,← inner_sub_left,mask_sub]
  exact Mask.disjoint_inner ((section_iff hD.compl _).mp (mask_supported hD.compl u))
    ((section_iff hD _).mp (mask_supported hD v)) disjoint_compl_left

private theorem mass_split (hD : MeasurableSet D) (v : RealSpace m) :
    massOn hD v + massOn hD.compl v = ‖v‖^2 := by
  unfold massOn
  rw [← mask_sub hD v,norm_sub_sq_real,mask_pair,real_inner_self_eq_norm_sq]
  ring

/-- Reserve an extra mixed term for the orthogonality estimate. -/
private theorem local_error (hD : MeasurableSet D) (u v : RealSpace m)
    {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    massOn hD u + a*(‖u‖*‖mask hD (u-v)‖) ≤
      massOn hD v + a^2*‖u‖^2 + (4/a^2)*massOn hD (u-v) := by
  have hl : massOn hD u ≤ massOn hD v + 2*⟪u,mask hD (u-v)⟫_ℝ := by
    have hs := sq_nonneg ‖mask hD u - mask hD v‖
    rw [norm_sub_sq_real] at hs
    unfold massOn
    rw [mask_pair,map_sub,inner_sub_right,real_inner_self_eq_norm_sq]
    linarith only [hs]
  calc
    _ ≤ massOn hD v + 4*(‖u‖*‖mask hD (u-v)‖) := by
      have hc : 2+a ≤ 4 := by linarith only [ha']
      linarith only [hl,real_inner_le_norm u (mask hD (u-v)),
        mul_le_mul_of_nonneg_right hc (mul_nonneg (norm_nonneg u) (norm_nonneg (mask hD (u-v))))]
    _ ≤ _ := by
      rw [add_assoc]
      apply add_le_add le_rfl
      unfold massOn
      field_simp
      linarith only [sq_nonneg (a^2*‖u‖ - 2*‖mask hD (u-v)‖)]

/-- Orthogonality pays for a strict gain on the region where u agrees with v. -/
theorem strict (hD : MeasurableSet D) (u v : RealSpace m) (h : ⟪u,v⟫_ℝ = 0)
    {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    (1+a)*massOn hD u ≤ ‖v‖^2 + 4*a^2*‖u‖^2 + (4/a^2)*massOn hD (u-v) := by
  have he : massOn hD u = ⟪u,mask hD (u-v)⟫_ℝ - ⟪u,mask hD.compl v⟫_ℝ := by
    rw [map_sub,← mask_sub hD v,inner_sub_right,inner_sub_right,h,mask_pair hD u u,
      real_inner_self_eq_norm_sq,massOn]
    ring
  have ht := sq_nonneg ‖a • u + mask hD.compl v‖
  rw [norm_add_sq_real,real_inner_smul_left,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at ht
  have hs : massOn hD v + ‖mask hD.compl v‖^2 = ‖v‖^2 := mass_split hD v
  linarith only [local_error hD u v ha ha',congrArg (a*·) he,ht,hs,
    mul_le_mul_of_nonneg_left (real_inner_le_norm u (mask hD (u-v))) ha.le,
    sq_nonneg (a*‖u‖),sq_nonneg ‖mask hD.compl v‖]

/-- Compare with opposite signs on disjoint regions, counting the mass of v once. -/
theorem two_sides (hD : MeasurableSet D) (hE : MeasurableSet E₀) (hd : Disjoint D E₀)
    (u v : RealSpace m) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    massOn hD u + massOn hE u ≤ ‖v‖^2 + 4*a^2*‖u‖^2 +
      (4/a^2)*(massOn hD (u-v) + massOn hE (u+v)) := by
  have hv : massOn hE v ≤ massOn hD.compl v :=
    mask_sq_mono hE v hD.compl (fun _ hx hy => disjoint_left.mp hd hy hx)
  have hb := local_error hE u (-v) ha ha'
  rw [sub_neg_eq_add,show massOn hE (-v) = massOn hE v by
    simp only [massOn,map_neg,norm_neg]] at hb
  have hn (w : RealSpace m) : 0 ≤ a*(‖u‖*‖w‖) := by positivity
  linarith only [local_error hD u v ha ha',hb,hv,mass_split hD v,sq_nonneg (a*‖u‖),
    hn (mask hD (u-v)),hn (mask hE (u+v))]

end Local

end DrumProof.Grid.Frequency
