-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.CompactStacks

@[expose] public noncomputable section
namespace DrumProof.LongSlab

set_option autoImplicit false

private theorem normalize_count_drum {d : ℕ} {U : Set (E d)} (hU : Drum U) {s : ℝ}
    (hs : 0 < s) (p : E d) (k : ℝ) :
    deficit (translateSet (dilateSet s⁻¹ U) p) (s*k) = deficit U k := by
  have hi := inv_pos.mpr hs
  have hV := (hU.dilate hi).2.1
  have hp : (translateSet (dilateSet s⁻¹ U) p).Nonempty := by
    obtain ⟨x,hx⟩ := hV
    exact ⟨x+p,by simpa [translateSet] using hx⟩
  have hc : count (translateSet (dilateSet s⁻¹ U) p) ((s*k)^2) =
      count (dilateSet s⁻¹ U) ((s*k)^2) := by
    simp only [count,ite_eq_right hp.ne_empty,ite_eq_right hV.ne_empty,eigenvalue_translateSet]
  have hpow (m : ℕ) : s⁻¹ ^ m * (s*k)^m = k^m := by
    rw [← mul_pow,inv_mul_cancel_left₀ hs.ne']
  rw [deficit,deficit,vol_translateSet,vol_dilateSet hi,hc,count_dilateSet hi,hpow 2,
    mul_comm (s⁻¹ ^ d) (vol U),← mul_assoc,mul_assoc,hpow d]

/-- Normalizing the drum and frequency preserves the deficit at every positive stretch. -/
theorem box_deficit {d : ℕ} {U : Set (E d)} {e : E d} {s L : ℝ} (hU : Drum U)
    (he : ‖e‖ = 1) (hs : 0 < s) (hl : 0 < L) (p : E d) (k : ℝ) :
    deficit (stretch (translateSet (dilateSet s⁻¹ U) p) e L) (s*k) = deficit (stretch U e L) k := by
  have hcomm (V : Set (E d)) :
      stretch (translateSet V p) e L = translateSet (stretch V e L) (dilation e L p) := by
    have ht (A : Set (E d)) (q : E d) : translateSet A q = (· + q) '' A := by
      rw [Set.image_add_right]
      simp only [translateSet,Set.preimage,sub_eq_add_neg]
    change dilation e L '' translateSet V p = translateSet (dilation e L '' V) (dilation e L p)
    simp only [ht,Set.image_image,map_add]
  rw [hcomm,Slice.stretch_dilate_comm _ _ _ _ (inv_ne_zero hs.ne')]
  exact normalize_count_drum (stretched_drum hU he hl) hs (dilation e L p) k

/-- The stretch threshold for the normalized drum also works for the original drum. -/
theorem box_all {d : ℕ} {U : Set (E d)} {e : E d} {s : ℝ} (hU : Drum U) (he : ‖e‖ = 1)
    (hs : 0 < s) {p : E d} (h : AllStretch (translateSet (dilateSet s⁻¹ U) p) e) :
    AllStretch U e := by
  obtain ⟨L₀,h₀,hstretch⟩ := h
  refine ⟨L₀,h₀,?_⟩
  intro L hL k hk
  rw [← box_deficit hU he hs (h₀.trans_le hL) p k]
  exact hstretch L hL (s*k) (mul_pos hs hk)

end DrumProof.LongSlab
