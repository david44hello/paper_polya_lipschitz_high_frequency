-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.SlabUse
public import DrumProof.ScaleBody

@[expose] public noncomputable section
namespace DrumProof.LongSlab
open MeasureTheory

set_option autoImplicit false

/-- Translating the rescaled body and rescaling the frequency preserve the deficit. -/
theorem normalize_count {d : ℕ} {U : Set (E d)} (hU : Body U) {s : ℝ}
    (hs : 0 < s) (p : E d) (k : ℝ) :
    deficit (translateSet (dilateSet s⁻¹ U) p) (s*k) = deficit U k := by
  have hi := inv_pos.mpr hs
  have hV := (body_scale hU hi).2.1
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

/-- A strict trial space contributes its full dimension to the closed count. -/
theorem trial_count {d : ℕ} (hd : 1 ≤ d) {U : Set (E d)} (hU : Drum U)
    {k : ℝ} {n : ℕ} (h : Trial U (k^2) n) : n ≤ count U (k^2) := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ n =>
    obtain ⟨V,_,hV,hN,hE⟩ := h
    apply (le_count_iff_eig_le hd hU.finiteOpen (Nat.succ_pos n)).mpr
    change sInf (dirichletUpperBounds U n) ≤ k^2
    refine csInf_le ⟨0,?_⟩ ⟨V,hV,hN,?_⟩
    · rintro c ⟨W,hW,hM,hc⟩
      obtain ⟨v,hv,hv'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (show W ≠ ⊥ by rintro rfl; simp at hM)
      have hp : 0 ≤ energy v := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      exact nonneg_of_mul_nonneg_left (hp.trans (hc v hv)) (mass_positive (hW hv) hv')
    · intro v hv
      by_cases hz : v = 0
      · subst v
        simp [energy,gradSq,pd,mass]
      exact (hE v hv hz).le

end DrumProof.LongSlab
