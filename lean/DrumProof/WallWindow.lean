-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.WallLocalEnergy
public import DrumProof.WindowMass
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter
open scoped ENNReal InnerProductSpace

variable {m : ℕ} {D G : Set (E m)} {hD : MeasurableSet D}
    {σ : Measure (E m)} [IsFiniteMeasure σ] {θ : E m → ℝ} {L : ℝ}
    (hf : volume D ≠ ⊤) (hG : MeasurableSet G) (ht : θ ∈ testFunctions G)
    (ha : ∀ x, |θ x| ≤ 1) (hb : ∀ i x, |pd i θ x| ≤ L)

include ht ha in
private theorem window_mask_le (x : RealSpace m) :
    ∀ᵐ t, ‖θ t * x t‖ ≤ ‖mask hG x t‖ := by
  filter_upwards [mask_ae hG x] with t hm
  rw [hm]
  by_cases h : t ∈ G
  · rw [indicator_of_mem h,norm_mul,Real.norm_eq_abs (θ t)]
    exact mul_le_of_le_one_left (norm_nonneg _) (ha t)
  have hz : θ t = 0 := image_eq_zero_of_notMem_tsupport (fun e => h (ht.2.2 e))
  rw [indicator_of_notMem h,hz,zero_mul]

omit [IsFiniteMeasure σ] in
include hG ha in
/-- The volume representative of the completed cutoff is pointwise
multiplication by the window, almost everywhere. -/
theorem wall_window_ae (w : WallSpectrum hD σ) (M : w.space →L[ℝ] w.space)
    (he : ∀ x, M (w.i x) = w.i (coreCut hD hf ht x)) (z : w.space) :
    ⇑(w.J (M z)).val =ᵐ[volume] fun t => θ t * (w.J z).val t := by
  let W (x : RealSpace m) : RealSpace m := (window_mem ht x).toLp _
  have hW (x) : ⇑(W x) =ᵐ[volume] fun t => θ t * x t := (window_mem ht x).coeFn_toLp
  have hl : LipschitzWith ‖mask hG‖₊ W := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm,dist_eq_norm]
    refine le_trans ?_ ((mask hG).le_opNorm (x-y))
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Lp.coeFn_sub (W x) (W y),hW x,hW y,Lp.coeFn_sub x y,
      window_mask_le hG ht ha (x-y)] with t hs hx hy hd hm
    rw [hs,Pi.sub_apply,hx,hy,← mul_sub,← Pi.sub_apply,← hd]
    exact hm
  let J := (sectionSpace hD).subtypeL.comp w.J
  have h : ∀ y, J (M y) = W (J y) := by
    apply isClosed_property w.dense
      (isClosed_eq (J.continuous.comp M.continuous) (hl.continuous.comp J.continuous))
    intro x
    change (w.J (M (w.i x))).val = W (w.J (w.i x)).val
    rw [he,w.agree,w.agree]
    apply Lp.ext
    have hc := smoothCore_rep hD hf (coreCut hD hf ht x)
    rw [coreCut_val] at hc
    exact hc.symm.trans ((EventuallyEq.rfl.mul (smoothCore_rep hD hf x)).trans (hW x.val.val).symm)
  change ⇑(J (M z)) =ᵐ[volume] fun t => θ t * J z t
  rw [h]
  exact hW (J z)

include ht ha in
private theorem window_pair_bound (x y z : RealSpace m)
    (hz : ⇑z =ᵐ[volume] fun t => θ t * (θ t * x t)) :
    ⟪x+y,z⟫_ℝ ≤ (‖mask hG x‖ + ‖mask hG y‖) * ‖mask hG x‖ := by
  have hp : ⟪x+y,z⟫_ℝ = ⟪mask hG (x+y),z⟫_ℝ := by
    rw [L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [mask_ae hG (x+y),hz] with t hm he
    by_cases h : t ∈ G
    · rw [hm,indicator_of_mem h]
    have hzero : θ t = 0 := image_eq_zero_of_notMem_tsupport (fun e => h (ht.2.2 e))
    simp [he,hzero]
  have hn : ‖z‖ ≤ ‖mask hG x‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [window_mask_le hG ht ha x,hz] with t hm he
    rw [he,norm_mul,Real.norm_eq_abs (θ t)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ha t)).trans hm
  rw [hp,map_add]
  exact (real_inner_le_norm _ _).trans
    (mul_le_mul (norm_add_le _ _) hn (norm_nonneg _) (by positivity))

include hG ha hb in
/-- Testing the mixed weak equation with the twice-cut vector bounds
the cutoff energy by the two local volume masses. -/
theorem wall_window_energy (w : WallSpectrum hD σ) (M : w.space →L[ℝ] w.space)
    (he : ∀ x, M (w.i x) = w.i (coreCut hD hf ht x)) (u v : w.space)
    (hw : ∀ y, ⟪u,y⟫_ℝ = ⟪w.J u + w.J v,w.J y⟫_ℝ) :
    ‖M u‖^2 ≤ (2 + m*L^2) * (‖mask hG (w.J u).val‖^2 + ‖mask hG (w.J v).val‖^2) := by
  let B := (mask hG).comp ((sectionSpace hD).subtypeL.comp w.J)
  have hp : ∀ z, ‖M z‖^2 ≤ ⟪z,M (M z)⟫_ℝ + m*L^2*‖B z‖^2 := by
    apply isClosed_property w.dense (isClosed_le (by fun_prop) (by fun_prop))
    intro x
    simp only [B,ContinuousLinearMap.comp_apply,he,w.agree]
    exact wall_cut_pair hf hG ht hb w x
  have ha' := wall_window_ae hf hG ht ha w M he
  have hm : ⟪w.J u + w.J v,w.J (M (M u))⟫_ℝ ≤ (‖B u‖ + ‖B v‖) * ‖B u‖ := by
    apply window_pair_bound hG ht ha (w.J u).val (w.J v).val (w.J (M (M u))).val
    filter_upwards [ha' (M u),ha' u] with t h₁ h₂
    rw [h₁,h₂]
  have h := hp u
  rw [hw] at h
  change _ ≤ (2 + m*L^2) * (‖B u‖^2 + ‖B v‖^2)
  linarith only [h,hm,sq_nonneg (‖B u‖ - ‖B v‖),sq_nonneg ‖B u‖,sq_nonneg ‖B v‖,
    show 0 ≤ m*L^2*‖B v‖^2 by positivity]

end DrumProof.Grid.Frequency
