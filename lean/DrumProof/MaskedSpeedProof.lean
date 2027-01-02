-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.SampledDimension
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Mask
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

open Frequency Module

variable {d : ℕ} [NeZero (d-1)]

/-- B6 for finitely many activations. The constants controlling the
activation gain and the transverse loss are chosen before the potential. -/
theorem finite_masked (hd : 2 ≤ d) : FiniteMaskedSpeed d := by
  refine ⟨1/8,1/2,by norm_num,by norm_num,?_⟩
  intro q r γ hq hq' hab hr hr' hg hg'
  obtain ⟨A₀,hA₀,⟨g₀⟩⟩ := Prototype.rates d hd hg (by linarith)
  let A := max (maskRate d) A₀
  have hA : 0 < A := hA₀.trans_le (le_max_right _ _)
  have ha₀ : maskRate d ≤ A := le_max_left _ _
  let g := g₀.increase (le_max_right (maskRate d) A₀)
  obtain ⟨H₀,hH₀,hh⟩ := prototypes d hg (by linarith) (by norm_num : (0:ℝ) < 1/8)
    (by norm_num) hq (by linarith) hr (by linarith) hab
  refine ⟨H₀,hH₀,?_⟩
  intro H hH
  obtain ⟨α₀,hα₀,hα⟩ := hh H hH
  have hp : 0 < H := by linarith
  obtain ⟨B,hB,hgeo⟩ := majority_budget d hp
  refine ⟨α₀,11*A,hα₀,by positivity,?_⟩
  intro α ha ha' ha''
  obtain ⟨a⟩ := hα α ha ha'
  refine ⟨13*A*B+1,by positivity,?_⟩
  intro M hm
  let J := 3 + √(3*M/γ+1)
  have hj : √2 ≤ J := by
    unfold J
    linarith [sqrt_nonneg (3*M/γ+1),show √(2:ℝ) ≤ 2 by norm_num]
  have hc : 3*M ≤ γ*(J^2-1) := by
    rw [← div_le_iff₀' hg]
    unfold J
    nlinarith only [sq_sqrt (show 0 ≤ 3*M/γ+1 by positivity),sqrt_nonneg (3*M/γ+1)]
  let D := potentialRate d M γ J + 12*M*|lowCost (d-1)|
  have hD : 0 ≤ D := by unfold D potentialRate; positivity
  refine ⟨D,hD,?_⟩
  intro F ho hb e he f I hi hf Z hz V hv
  have ht := transverse_nn hb.measure_lt_top.ne e
  by_cases hn : F.Nonempty
  · have hF : Drum F := ⟨ho,hn,hb.measure_lt_top.ne⟩
    let _ := hv.1
    obtain ⟨δ,hδ,hu⟩ := Partition.negative_chord a g le_rfl hg'.le hF hb he hz hm hi hv ha₀
    obtain ⟨p,hp',hint,hcost,hreg⟩ := hgeo hF he f
    obtain ⟨w,hw⟩ := fine_partition ho hb he hp ha hi hf hv.2.1 p hδ
    have h := w.count (ε := 1/8) (q := q) (r := r) (γ := γ) (cost := D*vol Z)
      hF hb he hp ha hi hA.le hp' hint hcost hreg (by
        intro x hx
        let v := w.chooseSlices hx
        obtain ⟨n,hn,D',hD'⟩ := hu w hw x hx v J hj hc
        exact w.sampled_dimension a g hz he v hi hx hv.2.1 le_rfl hq' hr'.le hg'.le
          hm hA.le hp' D' hn hD')
    unfold Gap
    linarith only [h,ht,mul_nonneg (show 0 ≤ 13*A*B by positivity)
      (duration_nonneg (partialTimes F f H I))]
  have hI : ∀ j, I j = ∅ := by
    intro j
    apply eq_empty_of_forall_notMem
    intro t hx
    obtain ⟨_,_,hs⟩ := active_witness hp ha (hi.subset j hx)
    exact hn ⟨_,hs⟩
  have hz' : duration I = 0 := by simp [duration,hI]
  have h₀ : 0 ≤ Gap F V := by
    rw [not_nonempty_iff_eq_empty.mp hn] at hv ⊢
    rw [negative_empty hv,Gap,finrank_bot,Nat.cast_zero,sub_zero]
    exact mul_nonneg (weyl_pos d).le (vol_nonneg _)
  rw [hz',mul_zero]
  have ht' := mul_nonneg (show 0 ≤ 13*A*B+1 by positivity) ht
  have hs := mul_nonneg (show 0 ≤ 13*A*B+1 by positivity) (duration_nonneg (partialTimes F f H I))
  linarith only [mul_nonneg hD (vol_nonneg Z),ht',hs,mul_nonneg pi_pos.le h₀]

theorem masked_speed (hd : 2 ≤ d) : MaskedSpeed d := masked_of_finite (finite_masked hd)

/-- The coarse comparison alone suffices for B1.2 and B1.1. -/
theorem directional_of_coarse (hd : 2 ≤ d) (hl : CoarseComparison d) :
    Potential d ∧ Directional d :=
  directional_of_finite hd hl (finite_masked hd)

end DrumProof.Grid.Mask
