-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.CompactStacks
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.LongSlab
open Set MeasureTheory Metric
open scoped Pointwise InnerProductSpace

set_option autoImplicit false

/-- Normalize an enclosing ball to radius one half about the midpoint of
the unit slab, transporting the convex sections to the new heights. -/
theorem box_stack {d : ℕ} {U : Set (E d)} {e z : E d} {s : ℝ} (hU : Drum U) (he : ‖e‖ = 1)
    (hs : 0 < s) (hsub : U ⊆ Metric.ball z (s/2))
    (hf : ∀ᵐ t : ℝ, Convex ℝ {x ∈ U | ⟪x,e⟫_ℝ = t}) :
    ∃ p : E d, Stack (translateSet (dilateSet s⁻¹ U) p) e 2 ∧
      vol (translateSet (dilateSet s⁻¹ U) p) = (s⁻¹)^d * vol U := by
  let c := (1/2 : ℝ) • e
  let p := c - s⁻¹ • z
  have hi := inv_pos.mpr hs
  refine ⟨p,?_,by rw [vol_translateSet,vol_dilateSet hi]⟩
  have htrans : translateSet (dilateSet s⁻¹ U) p = p +ᵥ dilateSet s⁻¹ U := by
    ext x
    rw [mem_vadd_set_iff_neg_vadd_mem,vadd_eq_add,neg_add_eq_sub]
    rfl
  rw [htrans]
  have hball : p +ᵥ dilateSet s⁻¹ U ⊆ ball c (1/2) := by
    rw [show dilateSet s⁻¹ U = s⁻¹ • U from preimage_smul_inv₀ hi.ne' U]
    have h : p +ᵥ (s⁻¹ • U) ⊆ p +ᵥ (s⁻¹ • ball z (s/2)) :=
      vadd_set_mono (smul_set_mono hsub)
    rwa [_root_.smul_ball hi.ne',Real.norm_eq_abs,abs_of_pos hi,← mul_div_assoc,
      inv_mul_cancel₀ hs.ne',Metric.vadd_ball,vadd_eq_add,
      show p + s⁻¹ • z = c from sub_add_cancel _ _] at h
  refine ⟨?_,he,?_,?_⟩
  · have hV := hU.dilate hi
    exact ⟨hV.1.vadd p,hV.2.1.vadd_set,(isBounded_ball.subset hball).measure_lt_top.ne⟩
  · intro x hx
    have hdist := mem_ball.mp (hball hx)
    rw [dist_eq_norm] at hdist
    have h := abs_real_inner_le_norm (x - c) e
    simp only [c,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
      he,one_pow,mul_one] at h
    obtain ⟨h₁,h₂⟩ := abs_lt.mp (h.trans_lt hdist)
    have ht : ⟪x,e⟫_ℝ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith,by linarith⟩
    refine ⟨ht,(norm_sub_le _ _).trans_lt ?_⟩
    have hn := norm_sub_norm_le x c
    have hc : ‖c‖ = 1/2 := by simp [c,norm_smul,he]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht.1,he]
    linarith only [hn,hc,hdist,ht.2]
  · have hmul := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hs.ne'
    have hsub' := (measurePreserving_sub_right volume ⟪p,e⟫_ℝ).quasiMeasurePreserving
    filter_upwards [hsub'.ae (hmul.ae hf)] with t ht
    change Convex ℝ {x ∈ U | ⟪x,e⟫_ℝ = s * (t - ⟪p,e⟫_ℝ)} at ht
    convert (ht.smul_preimage s).vadd p using 1
    ext x
    simp only [mem_ofPred_eq,mem_vadd_set_iff_neg_vadd_mem,vadd_eq_add,neg_add_eq_sub,
      dilateSet,inv_inv,mem_preimage,real_inner_smul_left,inner_sub_left,
      mul_right_inj' hs.ne',sub_left_inj]

end DrumProof.LongSlab
