-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.AnchorOpening
public import DrumProof.Gaps
public import DrumProof.Subdivision
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Metric
open scoped InnerProductSpace

set_option autoImplicit false

variable {d : ℕ} {U : Set (E d)} {e : E d} {R L k : ℝ}

/-- The stretch rescales heights by L, and the subsequent dilation rescales
both heights and transverse radii by k. -/
theorem boundary_scaled_stack : (hd : 2 ≤ d) → (hU : Stack U e R) → (f : Frame e) →
    (hL : 0 < L) → (hk : 0 < k) →
    let F := dilateSet k (stretch U e L)
    Drum F ∧ Bornology.IsBounded F ∧ vol F = k^d * (L * vol U) ∧
      (∀ᵐ x : ℝ, Convex ℝ (sectionAt F f x)) ∧
      (∀ x : ℝ, sectionAt F f x ⊆ ball 0 (k*R)) ∧
      ∀ x : ℝ, (sectionAt F f x).Nonempty → x ∈ Ioo 0 (k*L) := by
  intro _ hU f hL hk F
  have he := hU.2.1
  have hkl := mul_pos hk hL
  have hsec (x : ℝ) :
      sectionAt F f x = dilateSet k (sectionAt U f ((k*L)⁻¹ * x)) := by
    rw [← stretch_section he hL f U, mul_inv_rev, mul_assoc, mul_inv_cancel_left₀ hL.ne']
    ext y
    simp only [F,sectionAt,dilateSet,mem_ofPred_eq,Frame.point,smul_add,smul_smul,map_smul]
  have hcoord (x : ℝ) (y : E (d-1)) (hy : y ∈ sectionAt F f x) :
      x ∈ Ioo 0 (k*L) ∧ ‖y‖ < k*R := by
    rw [hsec] at hy
    have hp := hU.2.2.1 (f.point ((k*L)⁻¹ * x,k⁻¹ • y)) hy
    have hax (t : ℝ) (z : E (d-1)) : ⟪f.point (t,z),e⟫_ℝ = t := by
      simp [Frame.point,inner_add_left,real_inner_smul_left,f.orthogonal,he]
    rw [hax] at hp
    constructor
    · simpa only [mem_Ioo,lt_inv_mul_iff₀ hkl,inv_mul_lt_iff₀ hkl,mul_zero,mul_one] using hp.1
    · simpa only [Frame.point,add_sub_cancel_left,f.trans.norm_map,norm_smul,
        Real.norm_of_nonneg (inv_pos.mpr hk).le,inv_mul_lt_iff₀ hk] using hp.2
  refine ⟨(stretched_drum hU.1 he hL).dilate hk,?_,?_,?_,?_,?_⟩
  · refine isBounded_ball.subset (show F ⊆ ball 0 (k*L + k*R) from ?_)
    intro p hp
    obtain ⟨⟨x,y⟩,rfl⟩ := f.point_surjective he p
    obtain ⟨hx,hy⟩ := hcoord x y hp
    rw [mem_ball,dist_zero_right]
    refine (norm_add_le (x • e) (f.trans y)).trans_lt ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hx.1,he,mul_one,f.trans.norm_map]
    exact add_lt_add hx.2 hy
  · unfold F
    rw [vol_dilateSet hk,stretched_volume U he hL]
  · have ha := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero hkl.ne')
    filter_upwards [ha.tendsto_ae.eventually hU.2.2.2] with x hx
    rw [hsec]
    exact (Slice.convex_slice he f hx).smul_preimage k⁻¹
  · intro x y hy
    rw [mem_ball,dist_zero_right]
    exact (hcoord x y hy).2
  · rintro x ⟨y,hy⟩
    exact (hcoord x y hy).1

/-- Split the translation into ⌈ℓ⌉ equal steps of length at most one.
The original axial modulus controls each step after undoing both scalings. -/
theorem boundary_scaled_motion (hU : Drum U) (he : ‖e‖ = 1) (hL : 0 < L) (hk : 0 < k)
    {ℓ : ℝ} (hℓ : 1 ≤ ℓ) :
    let F := dilateSet k (stretch U e L)
    ∀ t : ℝ, |t| ≤ ℓ → change F (t • e) ≤ 2*ℓ * modScale U e L k := by
  intro F t ht
  have hS := stretched_drum hU he hL
  let n := ⌈ℓ⌉₊
  have hn : ℓ ≤ (n : ℝ) := Nat.le_ceil _
  have hp := zero_lt_one.trans_le (hℓ.trans hn)
  have hn' : (n : ℝ) ≤ 2*ℓ := by
    have h : (n : ℝ) < ℓ + 1 := Nat.ceil_lt_add_one (zero_le_one.trans hℓ)
    linarith only [h,hℓ]
  have hs : |t/n| ≤ 1 := by
    rw [abs_div,abs_of_pos hp,div_le_one hp]
    exact ht.trans hn
  have hstep := change_nsmul (hS.dilate hk) ((t/n) • e) n
  rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,mul_div_cancel₀ _ hp.ne'] at hstep
  refine hstep.trans (mul_le_mul hn' ?_ (vol_nonneg _) (by positivity))
  rw [change_dilate hk,smul_smul]
  calc
    _ ≤ k^d * DrumProof.axial (stretch U e L) e (1/k) := by
      refine mul_le_mul_of_nonneg_left (le_csSup (axial_bound hS.2.2 e _) ⟨_,?_,rfl⟩)
        (by positivity)
      rw [abs_mul,abs_of_pos (inv_pos.mpr hk),one_div]
      exact mul_le_of_le_one_right (inv_pos.mpr hk).le hs
    _ = modScale U e L k := by
      rw [(stretched_moduli hU he hL (by positivity : 0 < 1/k)).1,div_div,modScale]
      ring

end DrumProof.Grid.Frequency
