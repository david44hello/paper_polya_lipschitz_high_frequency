-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.Subdivision
public import DrumProof.Variation
public import Mathlib.MeasureTheory.Measure.ContinuousPreimage
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof
open MeasureTheory Set Filter
open scoped symmDiff ENNReal InnerProductSpace Topology

variable {d : ℕ} {U : Set (E d)} {e : E d}

theorem overlap_zero {r T : ℝ} (hr : U ⊆ Metric.ball 0 r) (ht : 2*r < T)
    (he : ‖e‖ = 1) : overlap U e T = 0 := by
  have h : U ∩ shift U (T • e) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro x ⟨hx,y,hy,rfl⟩
    have hx' : ‖y + T • e‖ < r := by simpa [Metric.mem_ball] using hr hx
    have hy' : ‖y‖ < r := by simpa [Metric.mem_ball] using hr hy
    have hm := norm_sub_le (y + T • e) y
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,he,mul_one] at hm
    linarith [le_abs_self T]
  simp [overlap,h,vol]

/-- An open drum of finite positive volume has a positive axial translation modulus at
every positive scale. No boundedness assumption is required. -/
theorem axial_pos (hU : Drum U) (he : ‖e‖ = 1) {h : ℝ} (hh : 0 < h) :
    0 < axial U e h := by
  obtain ⟨x,hx⟩ := hU.2.1
  have ht := truncate_tail hU.1 hU.2.2
  have hl := (truncate_vol hU.2.2).eventually (lt_mem_nhds
    (show vol U / 2 < vol U from half_lt_self hU.vol_pos))
  obtain ⟨n,hlo,hhi,hx'⟩ := (hl.and ((ht.eventually (gt_mem_nhds (half_pos hU.vol_pos))).and
    (tendsto_natCast_atTop_atTop.eventually_gt_atTop (dist x 0)))).exists
  let T := 2 * (n : ℝ) + h
  have hn : Drum (truncate U n) :=
    ⟨truncate_open hU.1 n,⟨x,hx,hx'⟩,truncate_finite hU.2.2 n⟩
  have hp : 0 < change U (T • e) := by
    have hb := change_transfer hn.2.2 hU.2.2 (T • e)
    rw [change_eq_overlap hn, overlap_zero (U := truncate U n) (r := n) inter_subset_right
      (show 2*(n:ℝ) < T by unfold T; linarith) he, symmDiff_comm] at hb
    linarith only [hb,hlo,hhi]
  have hs := change_subdivision hU e hh (show h ≤ T by unfold T; simp)
  exact pos_of_mul_pos_right ((mul_pos hp hh).trans_le hs) (by unfold T; positivity)

theorem cross_positive (hd : 2 ≤ d) (hU : Drum U) (he : ‖e‖ = 1)
    (ha : BddAbove (crossFluxes U e)) : 0 < crossArea U e := by
  obtain ⟨v,w,hv,hw,hvw⟩ := orthogonal_axes hd
  have hex : ∃ z : E d, z ≠ 0 ∧ ⟪z,e⟫_ℝ = 0 := by
    by_cases h : v - ⟪v,e⟫_ℝ • e = 0
    · refine ⟨w, norm_ne_zero_iff.mp (by rw [hw]; norm_num),?_⟩
      have ht := sub_eq_zero.mp h
      have hn : ⟪v,e⟫_ℝ ≠ 0 := by
        intro h0
        rw [h0,zero_smul] at ht
        rw [ht,norm_zero] at hv
        norm_num at hv
      rw [ht,real_inner_smul_left] at hvw
      rw [real_inner_comm]
      exact (mul_eq_zero.mp hvw).resolve_left hn
    · exact ⟨_,h,by simp [inner_sub_left,real_inner_smul_left,he]⟩
  obtain ⟨z,hz,hze⟩ := hex
  let v' := ‖z‖⁻¹ • z
  have hu : ‖v'‖ = 1 := by
    simp only [v',norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hz)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have hv' : ⟪v',e⟫_ℝ = 0 := by simp [v',real_inner_smul_left,hze]
  have hl : axial U v' 1 ≤ transverse U e 1 := by
    refine csSup_le ⟨_,0,by simp,rfl⟩ ?_
    rintro _ ⟨t,ht,rfl⟩
    refine le_csSup (transverse_bound hU.2.2 e 1) ⟨t • v',?_,?_,rfl⟩
    · simp [real_inner_smul_left,hv']
    · simpa [norm_smul,hu] using ht
  have h := transverse_bv d U hU e he ha 1 one_pos
  rw [one_mul] at h
  exact (axial_pos hU hu one_pos).trans_le (hl.trans h)

end DrumProof
