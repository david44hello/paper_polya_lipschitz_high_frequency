-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.RowSpectrum
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

set_option autoImplicit false

variable {n : ℕ} {H η l : ℝ} {k : ℤ} {s : Finset (Row n)}

def rowStrip (H l : ℝ) (s : Finset (Row n)) :=
  ⋃ p ∈ s, (firstFrame n).point ''
    (Ioo (sInf p.2) (sInf p.2 + l) ×ˢ baseCube H p)

private theorem strip_embedding (n : ℕ) :
    MeasurableEmbedding (firstFrame n).point := by
  have he : Topology.IsClosedEmbedding (firstFrame n).point :=
    ((firstFrame n).join (firstAxis_norm n)).isometry.isClosedEmbedding.comp
      (WithLp.homeomorphProd 2 ℝ (E n)).symm.isClosedEmbedding
  exact he.measurableEmbedding

private theorem strip_piece_measurable (H l : ℝ) (p : Row n) :
    MeasurableSet ((firstFrame n).point ''
      (Ioo (sInf p.2) (sInf p.2 + l) ×ˢ baseCube H p)) :=
  (strip_embedding n).measurableSet_image' (measurableSet_Ioo.prod
    (cube_open (d := n+1) H (fun i => p.1 i.succ)).measurableSet)

theorem rowStrip_measurable (H l : ℝ) (s : Finset (Row n)) :
    MeasurableSet (rowStrip H l s) := by
  apply s.measurableSet_biUnion
  exact fun p _ => strip_piece_measurable H l p

theorem rowStrip_subset_copied (hη : 0 < η) (hη' : η < 1) (hH : 10 ≤ H)
    (hs : separatedRows s) (hl : l ≤ 1) : rowStrip H l s ⊆ copied H η s := by
  refine Subset.trans ?_ ((baseRegion_subset_joined hs).trans
    ((self_subset_thickening hη _).trans (copied_margin hη hη' hH hs)))
  intro v hv
  obtain ⟨p,hp,a,⟨hx,hz⟩,rfl⟩ := mem_iUnion₂.mp hv
  refine mem_iUnion₂.mpr ⟨p,hp,a,⟨?_,hz⟩,rfl⟩
  rw [(hs.1 p hp).1]
  exact ⟨hx.1,hx.2.trans_le (by linarith only [hl,(hs.1 p hp).2])⟩

theorem rowStrip_vol (hH : 0 < H) (hs : separatedRows s)
    (hk : ∀ p ∈ s, p.1 0 = k) (hl : 0 < l) (hl' : l ≤ 1) :
    vol (rowStrip H l s) = l * boxCost H s := by
  let B := fun p : Row n => (firstFrame n).point ''
    (Ioo (sInf p.2) (sInf p.2 + l) ×ˢ baseCube H p)
  have hem := strip_embedding n
  have hd : PairwiseDisjoint (s : Set (Row n)) B := by
    intro p hp q hq hpq
    apply Set.disjoint_left.mpr
    rintro _ ⟨a,⟨hx,hz⟩,rfl⟩ ⟨b,hb,he⟩
    have hba : b = a := hem.injective he
    subst b
    have hsep := leftEndpoints_separated hH hs hk hp hq hpq hz hb.2
    apply (not_lt_of_ge hsep)
    exact abs_lt.mpr ⟨by linarith only [hl',hx.2,hb.1.1],
      by linarith only [hl',hx.1,hb.1.2]⟩
  have hv (p : Row n) : volume (B p) = ENNReal.ofReal l * volume (baseCube H p) := by
    unfold B
    rw [← ((firstFrame n).measure_preserving (firstAxis_norm n)).measure_preimage_emb hem,
      hem.injective.preimage_image, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Ioo, add_sub_cancel_left]
  have hf (p : Row n) : volume (B p) ≠ ⊤ := by
    rw [hv]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (cube_finite (d := n+1) H (fun i => p.1 i.succ))
  change volume.real (⋃ p ∈ s, B p) = _
  rw [measureReal_biUnion_finset hd (fun p _ => strip_piece_measurable H l p)
    (fun p _ => hf p)]
  calc
    _ = ∑ _p ∈ s, l * H^n := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Measure.real,hv,ENNReal.toReal_mul,ENNReal.toReal_ofReal hl.le]
      exact congrArg (l * ·) (cube_vol (d := n+1) hH (fun i => p.1 i.succ))
    _ = l * boxCost H s := by rw [Finset.sum_const,nsmul_eq_mul,boxCost]; ring

end DrumProof.Grid.Frequency
