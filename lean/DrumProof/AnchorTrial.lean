-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.AnchorSlabs
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

open scoped symmDiff

variable {d : ℕ} [NeZero (d-1)] {U V K F : Set (E d)} {e : E d} {L t η : ℝ}

def AnchorBound (U : Set (E d)) (f : Frame e) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ (t η : ℝ) (q : ℝ → ℝ), 0 < t ∧ t ≤ 1/250 ∧ 0 < η ∧
    Integrable q ∧ (∀ x, 0 ≤ q x) ∧ (∀ᵐ x, GoodAnchor f U t η A q x) ∧
    (∫ x, q x) < π*weyl d*vol U

/-- At large axial stretch the slab rank is absorbed into the integrated
budget. A fixed compact subset supplies the common margin. -/
theorem anchor_trial (hU : Drum U) (he : ‖e‖ = 1) (f : Frame e) (h : AnchorBound U f) :
    ∃ (K : Set (E d)) (M B C : ℝ), IsCompact K ∧ K ⊆ U ∧ 0 < M ∧ 0 ≤ C ∧
      B + C*vol (U \ K) < π*weyl d*vol U ∧
      ∀ V : Set (E d), Drum V → ∀ L : ℝ, M ≤ L →
      ∀ n : ℕ, Trial (stretch V e L) 1 n → π * n ≤ L*(B + C*vol (V \ K)) := by
  obtain ⟨A,hA,hW⟩ := wall_count d
  obtain ⟨t,η,q,ht,ht',hη,hi,hn,hq,hint⟩ := h A hA
  obtain ⟨g⟩ := scale_exists (d-1) ht ht' hη
  obtain ⟨D,_,hcount⟩ := hW ht ht' hη g 1 zero_lt_one
  let B := ∫ x, q x
  let C := g.move
  have hc : 0 ≤ C := g.move_nonneg ht
  have heps : 0 < (π*weyl d*vol U - B)/(C+1) := div_pos (sub_pos.mpr hint) (by positivity)
  obtain ⟨K,hk,hK,hvol⟩ := hU.1.measurableSet.exists_isCompact_sdiff_lt hU.2.2
    (ENNReal.ofReal_pos.mpr heps).ne'
  obtain ⟨H,hH,hs⟩ := anchor_buffer he f hK hU.1 hk
  refine ⟨K,(H*t)⁻¹,B,C,hK,hk,by positivity,hc,?_,?_⟩
  · have hh : vol (U \ K) < (π*weyl d*vol U - B)/(C+1) :=
      (ENNReal.toReal_lt_toReal (measure_ne_top_of_subset sdiff_subset hU.2.2)
        ENNReal.ofReal_ne_top).mpr hvol |>.trans_eq (ENNReal.toReal_ofReal heps.le)
    linarith only [(lt_div_iff₀ (by positivity : 0 < C+1)).mp hh,vol_nonneg (U \ K)]
  intro V hV L hL n hv
  have hp : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hl : 1 ≤ L*H*t := by
    rw [mul_assoc]
    exact (inv_le_iff_one_le_mul₀ (by positivity : 0 < H*t)).mp hL
  obtain ⟨j,W,hW',hw,hN,hE⟩ := hv.truncation.exists
  let F := truncate (stretch V e L) j
  have ho : IsOpen F := truncate_open (stretched_drum hV he hp).1 j
  have hb : Bornology.IsBounded F := isBounded_ball.subset inter_subset_right
  have hz : BoxUnion (∅ : Set (E d)) := ⟨∅,by simp⟩
  have hneg : Negative F ∅ 1 W := ⟨hW',hw,by simpa only [one_mul,empty_inter,
    setIntegral_empty,add_zero] using hE⟩
  obtain ⟨N,a,w,ha,ha',hd,hp'⟩ := anchor_slabs hb ho he f hK hA ht g hi hn hq hp hH hl (hs L hp)
  have hh := hcount ho hb f he hz hneg a ha ha' hd w
  rw [hN,show vol (∅ : Set (E d)) = 0 by simp [vol],mul_zero,add_zero] at hh
  apply (hh.trans hp').trans
  have hs' : F \ stretch K e L ⊆ stretch (V \ K) e L := by
    rintro _ ⟨⟨⟨x,hx,rfl⟩,_⟩,hn⟩
    exact ⟨x,⟨hx,fun hy => hn ⟨x,hy,rfl⟩⟩,rfl⟩
  have hfin : volume (stretch (V \ K) e L) ≠ ⊤ := by
    rw [measure_stretch _ he hp]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top_of_subset sdiff_subset hV.2.2)
  have hle : vol (F \ stretch K e L) ≤ L*vol (V \ K) :=
    (measureReal_mono hs' hfin).trans_eq (stretched_volume _ he hp)
  change L*B + C*vol (F \ stretch K e L) ≤ _
  linarith only [mul_le_mul_of_nonneg_left hle hc]

/-- Stability in volume is needed only at unit frequency. The reference
set alone supplies the transverse estimates. -/
def UnitStable (U : Set (E d)) (e : E d) :=
  ∀ V : ℕ → Set (E d), (∀ i, Drum (V i)) →
    Tendsto (fun i => volume (V i ∆ U)) atTop (𝓝 0) →
    ∀ L : ℕ → ℝ, (∀ i, 0 < L i) → Tendsto L atTop atTop →
    ∃ b : ℝ, b < weyl d*vol U ∧ ∀ᶠ i in atTop, ∀ n : ℕ,
      Trial (stretch (V i) e (L i)) 1 n → (n:ℝ)/L i ≤ b

theorem stable_of_anchor (hU : Drum U) (he : ‖e‖ = 1) (f : Frame e)
    (h : AnchorBound U f) : UnitStable U e := by
  intro V hV hv L hL hL'
  obtain ⟨K,M,B,C,_,_,_,hc,hg,htrial⟩ := anchor_trial hU he f h
  obtain ⟨r,hr,hr'⟩ := exists_between hg
  refine ⟨r/π,(div_lt_iff₀' pi_pos).mpr (by linarith only [hr']),?_⟩
  have hv' : Tendsto (fun i => vol (V i ∆ U)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,vol,ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hv
  have hh := (((hv'.add_const (vol (U \ K))).const_mul C).const_add B)
  rw [zero_add] at hh
  filter_upwards [hL'.eventually (eventually_ge_atTop M),hh.eventually (gt_mem_nhds hr)]
    with i hi hi'
  intro n hn
  have hp : vol (V i \ K) ≤ vol (V i ∆ U) + vol (U \ K) := by
    have hf := measure_union_ne_top
      (measure_ne_top_of_subset symmDiff_subset_union (measure_union_ne_top (hV i).2.2 hU.2.2))
      (measure_ne_top_of_subset (sdiff_subset (t := K)) hU.2.2)
    exact (measureReal_mono (show V i \ K ⊆ (V i ∆ U) ∪ (U \ K) from by
      rw [symmDiff_def]; tauto_set) hf).trans (measureReal_union_le _ _)
  have hu := (add_le_add_right (mul_le_mul_of_nonneg_left hp hc) B).trans hi'.le
  have hq := (htrial _ (hV i) _ hi n hn).trans (mul_le_mul_of_nonneg_left hu (hL i).le)
  rw [le_div_iff₀' pi_pos,← mul_div_assoc,div_le_iff₀ (hL i)]
  exact hq.trans_eq (mul_comm _ _)

end DrumProof.Grid.Frequency
