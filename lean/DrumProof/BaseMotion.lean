-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.JoinedTube
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

set_option autoImplicit false

/-- A transverse shift of length at most one preserves the axial coordinate.
Almost every point that changes membership does so under some neighboring cell motion. -/
theorem base_motion {n : ℕ} {s : Finset (Row n)} {H : ℝ} (hH : 10 ≤ H)
    (hs : separatedRows s) {q : E (n+1)} (hq : ⟪q,firstAxis n⟫_ℝ = 0) (hn : ‖q‖ ≤ 1) :
    change (baseRegion H s) q ≤ (Fintype.card (Offset n) : ℝ) * faceCost H s := by
  have hpos : 0 < H := by linarith
  have hzero : q 0 = 0 := by simpa [firstAxis,EuclideanSpace.inner_single_right] using hq
  let B (a : Offset n) := baseRegion H s ∆ shift (baseRegion H s) (motion H a)
  have hu : volume (baseRegion H s ∆ shift (baseRegion H s) q) ≤ volume (⋃ a, B a) := by
    apply measure_mono_ae
    have hc := clearPoints_ae n hpos
    filter_upwards [hc,(measurePreserving_sub_right volume q).quasiMeasurePreserving.ae hc]
      with v hv ht
    intro h
    obtain ⟨x,z,rfl,hz⟩ := hv
    obtain ⟨y,w,hw,hclear⟩ := ht
    have hxy := congrArg (fun u : E (n+1) => u 0) hw
    simp only [PiLp.sub_apply,firstFrame_point_zero,hzero,sub_zero] at hxy
    subst y
    have hd : dist ((firstFrame n).point (x,z)) ((firstFrame n).point (x,w)) < 2 := by
      rw [← hw,dist_eq_norm_sub,sub_sub_cancel]
      exact hn.trans_lt (by norm_num)
    obtain ⟨_,a,z',ha,he⟩ := near_cell (n := n) (by norm_num : (0:ℝ) < 2)
      (show 2 ≤ H by linarith) hz hclear hd
    refine mem_iUnion.mpr ⟨a,?_⟩
    simp only [B,symmDiff_def,shift_preimage,Set.mem_union,Set.mem_sdiff,Set.mem_preimage,
      ← sub_eq_add_neg] at h ⊢
    rwa [ha,he s,← hw]
  have hf (a : Offset n) : volume (B a) ≠ ⊤ := motion_symmDiff_finite hs hpos a
  have hsum := hu.trans (measure_iUnion_fintype_le volume B)
  apply (ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr (fun a _ => hf a)) hsum).trans
  rw [ENNReal.toReal_sum (fun a _ => hf a)]
  exact (Finset.sum_le_sum fun a _ => motion_le_faceCost hs hpos a).trans_eq (by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul])

end DrumProof.Grid.Frequency
