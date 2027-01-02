-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.SlabUse
public import DrumProof.ScaleBody
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.LongSlab
open Set MeasureTheory Metric Filter
open scoped Pointwise InnerProductSpace

set_option autoImplicit false

private theorem stack_of_small_diam {d : ℕ} {V : Set (E d)} {e : E d}
    (hV : Body V) (he : ‖e‖ = 1) (hc : (1/2 : ℝ) • e ∈ V)
    (hdiam : diam V < 1/4) : Stack V e 2 := by
  refine ⟨hV.drum,he,?_,Eventually.of_forall ?_⟩
  · intro x hx
    have hdist := (dist_le_diam_of_mem hV.2.2.1 hx hc).trans_lt hdiam
    rw [dist_eq_norm] at hdist
    have h := abs_real_inner_le_norm (x - (1/2 : ℝ) • e) e
    rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,he,
      one_pow,mul_one,mul_one] at h
    obtain ⟨h₁,h₂⟩ := abs_lt.mp (h.trans_lt hdist)
    have ht : ⟪x,e⟫_ℝ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith,by linarith⟩
    refine ⟨ht,(norm_sub_le _ _).trans_lt ?_⟩
    have hn := norm_sub_norm_le x ((1/2 : ℝ) • e)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0 : ℝ) < 1/2),he] at hn
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht.1,he]
    linarith only [hn,hdist,ht.2]
  · intro t x hx y hy a b ha hb hab
    refine ⟨hV.2.2.2 hx.1 hy.1 ha hb hab,?_⟩
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,hx.2,hy.2,
      ← add_mul,hab,one_mul]

/-- A uniform diameter-to-inradius bound allows normalization in any unit
direction, with a common positive lower bound on the resulting volume. -/
theorem normalize_stack {d : ℕ} (hd : 2 ≤ d) {R : ℝ} (hR : 0 < R) :
    ∃ v : ℝ, 0 < v ∧ ∀ U : Set (E d), Body U → Metric.diam U / inradius U ≤ R →
      ∀ e : E d, ‖e‖ = 1 →
        let s := 4*(R+1)*inradius U
        ∃ p : E d, Stack (translateSet (dilateSet s⁻¹ U) p) e 2 ∧
          v ≤ vol (translateSet (dilateSet s⁻¹ U) p) := by
  let r := 1/(8*(R+1))
  have hr : 0 < r := by unfold r; positivity
  refine ⟨vol (ball (0 : E d) r),ENNReal.toReal_pos
    (measure_ball_pos (μ := volume) _ hr).ne' measure_ball_lt_top.ne,?_⟩
  intro U hU hratio e he s
  have hi := hU.inradius_pos (by omega)
  have hs : 0 < s := by unfold s; positivity
  have hk := inv_pos.mpr hs
  obtain ⟨z,hz⟩ := half_inball (by omega) hU
  let c := (1/2 : ℝ) • e
  let p := c - s⁻¹ • z
  let V := dilateSet s⁻¹ U
  have hV : Body V := body_scale hU hk
  have hW : Body (p +ᵥ V) :=
    ⟨hV.1.vadd p,hV.2.1.vadd_set,hV.2.2.1.vadd p,hV.2.2.2.vadd p⟩
  have hball : ball c r ⊆ p +ᵥ V := by
    have hscale : V = s⁻¹ • U := preimage_smul_inv₀ hk.ne' U
    have hrad : s⁻¹ * (inradius U/2) = r := by
      unfold s r
      field_simp
      norm_num
    rw [hscale]
    have h : p +ᵥ (s⁻¹ • ball z (inradius U/2)) ⊆ p +ᵥ (s⁻¹ • U) :=
      vadd_set_mono (smul_set_mono hz)
    rwa [_root_.smul_ball hk.ne',Real.norm_eq_abs,abs_of_pos hk,hrad,
      Metric.vadd_ball,vadd_eq_add,show p + s⁻¹ • z = c from sub_add_cancel _ _] at h
  have hdiam : diam (p +ᵥ V) < 1/4 := by
    rw [diam_vadd,show diam V = s⁻¹ * diam U from diam_scale hU hk,inv_mul_lt_iff₀ hs]
    unfold s
    linarith only [(div_le_iff₀ hi).mp hratio,hi]
  have heq : translateSet V p = p +ᵥ V := by
    ext x
    rw [mem_vadd_set_iff_neg_vadd_mem,vadd_eq_add,neg_add_eq_sub]
    rfl
  refine ⟨p,?_⟩
  rw [heq]
  refine ⟨stack_of_small_diam hW he (hball (mem_ball_self hr)) hdiam,?_⟩
  unfold vol
  rw [← Measure.addHaar_ball_center volume c r]
  exact ENNReal.toReal_mono hW.drum.2.2 (measure_mono hball)

end DrumProof.LongSlab
