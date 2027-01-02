-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.CollapseInputs
public import DrumProof.CompactStacks

@[expose] public noncomputable section
namespace DrumProof.LongSlab
open Set MeasureTheory Real
open Grid Grid.Frequency
open scoped ENNReal InnerProductSpace

set_option autoImplicit false

variable {d : ℕ}

theorem below_le (hd : 1 ≤ d) {U : Set (E d)} (hU : Body U) (k : ℝ) :
    below U k ≤ count U (k^2) := by
  rw [below,count,ite_eq_right hU.2.1.ne_empty]
  exact Set.ncard_le_ncard (fun i hi => (show eigenvalue U i < k^2 from hi).le)
    (Slice.finite_modes hd hU.drum _)

theorem count_below (hd : 1 ≤ d) {U : Set (E d)} (hU : Body U) {k r : ℝ}
    (hk : 0 < k) (hr : k < r) : count U (k^2) ≤ below U r := by
  rw [count,ite_eq_right hU.2.1.ne_empty,below]
  have hs : k^2 < r^2 := (sq_lt_sq₀ hk.le (hk.trans hr).le).mpr hr
  exact Set.ncard_le_ncard (fun _ hi => lt_of_le_of_lt hi hs)
    ((Slice.finite_modes hd hU.drum (r^2)).subset fun i hi =>
      (show eigenvalue U i < r^2 from hi).le)

/-- The all-frequency directional estimate bounds the normalized strict count
uniformly since every translation costs at most twice the volume. -/
theorem ratio_bound (hd : 2 ≤ d) (hi : Slice.LineBound) :
    ∃ C : ℝ, 0 < C ∧ ∀ U : Set (E d), Body U → ∀ k : ℝ, 0 < k →
      relative U k ∈ Set.Icc 0 C := by
  obtain ⟨c,B,hc,hB,hdir⟩ := (directional_from_intervals hd hi).2
  obtain ⟨e,_,he,_⟩ := orthogonal_axes hd
  have hw := weyl_pos d
  refine ⟨(weyl d + 2*B) / weyl d,by positivity,?_⟩
  intro U hU k hk
  have hv := hU.drum.vol_pos
  have hf := hU.drum.2.2
  have hh : 0 ≤ 1/k := by positivity
  have ha := axial_nonneg hf e hh
  have ht : transverse U e (1/k) ≤ vol U + vol U := by
    refine csSup_le ⟨_,0,by simp,by simpa using hh,rfl⟩ ?_
    rintro _ ⟨q,_,_,rfl⟩
    exact translation_bound hf q
  have h := (mul_le_mul_of_nonneg_left
    (sub_le_sub (mul_nonneg hc.le ha) (mul_le_mul_of_nonneg_left ht hB.le))
    (pow_nonneg hk.le d)).trans (hdir U hU.1 hf e he k hk)
  unfold deficit at h
  unfold relative
  refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr ?_⟩
  rw [← mul_assoc,← mul_assoc,div_mul_cancel₀ _ hw.ne']
  apply le_trans (Nat.cast_le.mpr (below_le (by omega) hU k))
  linarith only [h]

end DrumProof.LongSlab
