-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.AspectFailure
public import DrumProof.CollapseBounds
public import DrumProof.CollapseRatio
public import DrumProof.DiameterVolume
public import DrumProof.AspectSequence
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.LongSlab
open Set MeasureTheory Real Filter Metric Module
open Grid Grid.Frequency Barrier
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

variable {d : ℕ}

/-- The large volume limit excludes a sequence approaching the classical
density on the compact range of scaled inradii. The closed count is
tested against the strict trace at a slightly larger frequency. -/
theorem aspect_limit (hd : 3 ≤ d) (hi : Slice.LineBound)
    (hj : JohnSizes d) (hf : CollapseLimit d) (hw : Slice.TangWang)
    (hh : HigherOrder) : CompactAspect d := by
  by_contra hn
  obtain ⟨K,U,x,T,k,Y,hK,hu,hT,hk,hl,hr,hy,hy',hg⟩ := aspect_failure hn
  let r := fun i => (1 + smallPrice i) * k i
  have hpos (i) : 0 < r i := mul_pos (add_pos one_pos (smallPrice_pos i)) (hk i)
  have hlt (i) : k i < r i := lt_mul_of_one_lt_left (hk i) (lt_add_of_pos_right _ (smallPrice_pos i))
  have ha : 0 < 1/(2*(d:ℝ)) := by
    have : 0 < d := by omega
    positivity
  have h₁ (i) : 1/(2*d) ≤ r i * inradius (U i) :=
    (hl i).trans (mul_le_mul_of_nonneg_right (hlt i).le ((hu i).inradius_pos (by omega)).le)
  have h₂ (i) : r i * inradius (U i) ≤ 2*K := by
    unfold r
    rw [mul_assoc]
    exact mul_le_mul (by linarith only [smallPrice_le i]) (hr i) (ha.le.trans (hl i)) (by norm_num)
  obtain ⟨hdia,hsecond⟩ := shape_limits hd hj hu hT hpos ha h₁ hy hy'
  have hvol := diameter_tendsto (by omega) hu hpos ha h₁ hdia
  obtain ⟨C,_,hb⟩ := ratio_bound (by omega : 2 ≤ d) hi
  obtain ⟨z,_,φ,hφ,hz⟩ := isCompact_Icc.tendsto_subseq (fun i => hb _ (hu i) _ (hpos i))
  have hz' : 1 ≤ z := by
    refine le_of_tendsto_of_tendsto ((target_limit d).comp hφ.tendsto_atTop) hz
      (Eventually.of_forall fun i => ?_)
    exact compare_ratios (hu (φ i)).drum.vol_pos (hk (φ i)) _ (hg (φ i))
      (Nat.cast_le.mpr (count_below (by omega) (hu (φ i)) (hk _) (hlt _)))
  obtain ⟨m,hm,hmd,hlim,hshape⟩ := hf (U ∘ φ) (x ∘ φ) (T ∘ φ) (r ∘ φ)
    (fun i => hu _) (fun i => hT _) (fun i => hpos _) _ _ ha (fun i => h₁ _)
    (fun i => h₂ _) (hvol.comp hφ.tendsto_atTop) z hz
  refine hz'.not_gt (ratio_exclusion hd hm hmd hlim hw hh ?_)
  intro h
  by_contra hd'
  obtain ⟨M,hM⟩ := hshape h
  have hhigh := ((hsecond hd').comp hφ.tendsto_atTop).eventually (eventually_gt_atTop M)
  obtain ⟨i,hi',hi''⟩ := (hM.and_eventually hhigh).exists
  exact (not_lt_of_ge hi') hi''

theorem aspect_errors (hd : 3 ≤ d) (hi : Slice.LineBound)
    (hj : JohnSizes d) (hf : CollapseLimit d) (hw : Slice.TangWang)
    (hh : HigherOrder) : AspectErrors d :=
  compact_aspect_errors (aspect_limit hd hi hj hf hw hh)

end DrumProof.LongSlab
