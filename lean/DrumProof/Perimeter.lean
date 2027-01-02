-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.Flux
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology

variable {d : ℕ} {U : Set (E d)} {e : E d} {c K k : ℝ}

theorem measure_shift (U : Set (E d)) (q : E d) : volume (shift U q) = volume U := by
  simp only [shift, Set.image_add_right, measure_preimage_add_right]

theorem translation_bound (hv : volume U ≠ ⊤) (q : E d) :
    change U q ≤ vol U + vol U := by
  have ht : volume (shift U q) ≠ ⊤ := by rwa [measure_shift]
  calc
    change U q ≤ volume.real (U ∪ shift U q) :=
      measureReal_mono symmDiff_subset_union (measure_union_ne_top hv ht)
    _ ≤ volume.real U + volume.real (shift U q) := measureReal_union_le _ _
    _ = _ := by simp only [Measure.real, measure_shift, vol]

theorem axial_bound (hv : volume U ≠ ⊤) (e : E d) (h : ℝ) :
    BddAbove {s | ∃ t : ℝ, |t| ≤ h ∧ s = change U (t • e)} := by
  refine ⟨vol U + vol U, ?_⟩
  rintro _ ⟨t,_,rfl⟩
  exact translation_bound hv _

theorem axial_nonneg (hv : volume U ≠ ⊤) (e : E d) {h : ℝ} (hh : 0 ≤ h) :
    0 ≤ axial U e h :=
  (vol_nonneg _).trans (le_csSup (axial_bound hv e h) ⟨0,by simpa using hh,rfl⟩)

theorem axial_mono (hv : volume U ≠ ⊤) (e : E d) {h t : ℝ} (hh : 0 ≤ h) (ht : h ≤ t) :
    axial U e h ≤ axial U e t := by
  refine csSup_le ⟨_,0,by simpa using hh,rfl⟩ ?_
  rintro _ ⟨s,hs,rfl⟩
  exact le_csSup (axial_bound hv e t) ⟨s, hs.trans ht,rfl⟩

@[simp] theorem stretch_one (U : Set (E d)) (e : E d) : stretch U e 1 = U := by
  simp [stretch]

/-- Restrict the stretch estimate to the original scale and drop its nonnegative axial term. -/
theorem AxisEstimate.original (h : AxisEstimate U e c K)
    (hv : volume U ≠ ⊤) (hc : 0 < c) (hk : 0 < k) (ht : K ≤ k) :
    c * k ^ (d-1) * crossArea U e ≤ deficit U k := by
  have ha := axial_nonneg hv e (show 0 ≤ 1/k by positivity)
  have h₁ := h 1 one_pos k ht
  rw [stretch_one, mul_one, mul_one] at h₁
  exact le_trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (mul_nonneg hk.le ha)) (by positivity)) h₁

/-- Theorem A4.1 by a second route via Theorem B8.1. The two axes may have different
thresholds. Only the positive constant must be uniform. -/
theorem finite_saving_of_axes (hd : 2 ≤ d) (h : AxisSaving d) : FiniteSaving d := by
  obtain ⟨c,hc,haxis⟩ := h
  obtain ⟨e,f,he,hf,hef⟩ := orthogonal_axes hd
  refine ⟨c/2,by positivity,?_⟩
  intro U hU hp
  obtain ⟨K,hK,h₁⟩ := haxis U hU e he (hp.cross e)
  obtain ⟨J,hJ,h₂⟩ := haxis U hU f hf (hp.cross f)
  refine ⟨max K J,hK.trans_le (le_max_left _ _),?_⟩
  intro k hk
  obtain ⟨hKk,hJk⟩ := max_le_iff.mp hk
  have hk0 := hK.trans_le hKk
  have hp' := perimeter_le_two_cross hp he hef
  have hbound := mul_le_mul_of_nonneg_left hp' (show 0 ≤ c * k^(d-1) by positivity)
  have hsum := add_le_add (h₁.original hU.2.2 hc hk0 hKk) (h₂.original hU.2.2 hc hk0 hJk)
  linarith only [hbound,hsum]

theorem lipschitz_of_finite (h : FiniteSaving d) (hgeom : LipschitzArea d) :
    LipschitzSaving d := by
  obtain ⟨c,hc,H⟩ := h
  refine ⟨c,hc,?_⟩
  intro U ho hn hb hl
  obtain ⟨hp,he⟩ := hgeom U ho hn hb hl
  rw [← he]
  exact H U ⟨ho,hn,hb.measure_lt_top.ne⟩ hp

end DrumProof
