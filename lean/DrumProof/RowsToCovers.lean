-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.RowAperture
public import DrumProof.LongVolume
public import DrumProof.RowTotals
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

open Module Barrier

variable {n : ℕ} {F : Set (E (n+2))} {e : E (n+2)} {f : Frame e}
    {H α t η : ℝ} {s : Finset (Row n)} {k : ℕ → ℤ} {N : ℕ}

theorem covers_of_rows (h : RowComparison n) : RowCovers (n+2) := by
  obtain ⟨a,C,t₀,H₀,ha,hC,ht₀,hH₀,hrow⟩ := h
  let W := π*weyl (n+2)
  have hW : 0 < W := mul_pos pi_pos (weyl_pos _)
  refine ⟨a,C+W,t₀,H₀,ha,add_pos hC hW,ht₀,hH₀,?_⟩
  intro t ht ht' ht'' η hη hη' H hH α hα hα' F hF hb e he f hr
  have hH' : 0 < H := by linarith
  have hα'' : α ≤ 1/2 := by linarith
  let s : Finset (Row n) := hr.toFinset
  have hs : (s : Set (Row n)) = longRows F f H α := hr.coe_toFinset
  have hsep := separatedRows_of_longRows hs hF.1 hb he hH' hα
  obtain ⟨R,hR⟩ := hb.subset_ball 0
  obtain ⟨k,N,hk,hstep,hleft,hright,hN,hcover⟩ := exists_rowRange s hH' R
  let rows (i : ℕ) := slabRows s (k i)
  have hm (i : ℕ) : ∀ p ∈ rows i, p.1 0 = k i := fun _ hp => (Finset.mem_filter.mp hp).2
  choose w hcore hzero hw hp hc hu using fun i => hrow t ht ht' ht'' η hη hη' H hH
    (k i) (rows i) (hm i) (separatedRows_slabRows hsep _)
  let l := fun i => H*k i
  have hl (i : ℕ) : l (i+1) = H*(k i+1) := by simp [l,hstep]
  have hlen (i : ℕ) : l (i+1)-l i = H := by rw [hl]; unfold l; ring
  let g := f.swap he (firstAxis_norm n)
  have hg : ‖f.trans (firstAxis n)‖ = 1 := (f.trans.norm_map _).trans (firstAxis_norm n)
  have hdom (x : ℝ) (hx : (sectionAt F g x).Nonempty) : x ∈ Ioo (l 0) (l N) := by
    obtain ⟨h₁,h₂⟩ := section_inside g hR hg hx
    exact ⟨hleft.trans h₁,h₂.trans hright⟩
  have hspan : l 0 < l N := by
    obtain ⟨x,hx⟩ := hF.2.1
    have h₀ : 0 ≤ R := (norm_nonneg _).trans (mem_ball_zero_iff.mp (hR hx)).le
    exact hleft.trans_le ((neg_nonpos.mpr h₀).trans (h₀.trans hright.le))
  let X := massLong F f H α
  let Y := irregularity F f H α hr
  have hX : 0 ≤ X := by unfold X massLong; positivity
  have hY : 0 ≤ Y := irregularity_nonneg _ _ _ _ _
  have he₀ : 0 ≤ ends F f H α hr := Finset.sum_nonneg fun _ _ => vol_nonneg _
  have hj₀ : 0 ≤ jumps F f H α := Finset.sum_nonneg fun _ _ => measureReal_nonneg
  have hd₀ : 0 ≤ discrepancy F f H α := measureReal_nonneg
  have hx : (∑ i ∈ Finset.range N, H*boxCost H (rows i)) = X := by
    rw [sum_slabRows_boxCost H hk hcover]
    unfold X massLong
    rw [← hs,Set.ncard_coe_finset]
    rfl
  have hy : (∑ i ∈ Finset.range N, H*faceCost H (rows i)) ≤ Y := by
    refine (faces_total hs hF he hH' hα hα'' hk N).trans ?_
    unfold Y irregularity
    linarith only [hd₀,he₀]
  have hv : (∑ i ∈ Finset.range N, H*vol (baseRegion H (rows i))) ≤ vol F + Y := by
    refine ((base_total hs hF he hH' hα hα'' hk N).trans
      (long_volume hF hb he f hH' hα hα'')).trans ?_
    unfold Y irregularity
    linarith only [hj₀,he₀]
  obtain ⟨h₁,h₂,h₃⟩ := row_totals (fun i => (w i).p) (fun i => (w i).c) (fun i => (w i).u)
    (fun i => boxCost H (rows i)) (fun i => faceCost H (rows i))
    (fun i => vol (baseRegion H (rows i))) hH' hC hη hX hY hW.le hx hy hv
    (fun i _ => hp i) (fun i _ => hc i) (fun i _ => hu i)
  refine ⟨⟨_,hg,g,N,l,hspan,fun i _ => hlen i,hdom,w,h₁,h₂,h₃,?_⟩⟩
  have hopen := row_aperture hs hF hb he hH' hα hα'' hk N w hcore hzero hw
  rw [sum_slabRows hk hcover (fun p => occupied F f H p.1 (sInf p.2))] at hopen
  simp_rw [hl]
  refine hopen.trans ?_
  change discrepancy F f H α + ends F f H α hr ≤ _
  unfold irregularity
  linarith only [hj₀]

theorem directional_of_rows (h : RowComparison n) : Potential (n+2) ∧ Directional (n+2) :=
  directional_of_covers (by omega) (covers_of_rows h)

end DrumProof.Grid.Frequency
