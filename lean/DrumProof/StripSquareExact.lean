-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.StripModes
public import DrumProof.StripFubini
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

set_option autoImplicit false

variable {n : ℕ} {H l : ℝ} {s : Finset (Row n)} {k : ℤ}

/-- Separated rows give an exact decomposition of the square mass on the strip. -/
theorem strip_square_eq (hH : 0 < H) (hs : separatedRows s)
    (hk : ∀ p ∈ s, p.1 0 = k) (hl : 0 < l) (hl' : l ≤ 1)
    {g : E (n+1) → ℝ} (hg : MemLp g 2) :
    stripSquare H l s g = ∫ x in rowStrip H l s, g x ^ 2 := by
  let B := fun p : Row n => (firstFrame n).point ''
    (Ioo (sInf p.2) (sInf p.2 + l) ×ˢ baseCube H p)
  have hem : MeasurableEmbedding (firstFrame n).point := by
    have he : Topology.IsClosedEmbedding (firstFrame n).point :=
      ((firstFrame n).join (firstAxis_norm n)).isometry.isClosedEmbedding.comp
        (WithLp.homeomorphProd 2 ℝ (E n)).symm.isClosedEmbedding
    exact he.measurableEmbedding
  have hm (p : Row n) : MeasurableSet (B p) :=
    hem.measurableSet_image' (measurableSet_Ioo.prod
      (cube_open (d := n+1) H (fun i => p.1 i.succ)).measurableSet)
  have hd : PairwiseDisjoint (s : Set (Row n)) B := by
    have hlen : l ∈ Ioc (0 : ℝ) 1 := ⟨hl, hl'⟩
    intro p hp q hq hpq
    apply Set.disjoint_left.mpr
    rintro _ ⟨a,⟨hx,hz⟩,rfl⟩ ⟨b,hb,he⟩
    have hba : b = a := hem.injective he
    subst b
    have hsep := leftEndpoints_separated hH hs hk hp hq hpq hz hb.2
    apply (not_lt_of_ge hsep)
    exact abs_lt.mpr ⟨by linarith only [hlen.2,hx.2,hb.1.1],
      by linarith only [hlen.2,hx.1,hb.1.2]⟩
  have hmp := (firstFrame n).measure_preserving (firstAxis_norm n)
  symm
  change (∫ x in ⋃ p ∈ s, B p, g x ^ 2) = _
  rw [integral_biUnion_finset s (s := B) (fun p _ => hm p) hd
    (fun _ _ => hg.integrable_sq.integrableOn)]
  unfold stripSquare
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold B
  rw [hmp.setIntegral_image_emb hem, Measure.volume_eq_prod, ← Measure.prod_restrict,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hi : Integrable (fun w : ℝ × E n => g ((firstFrame n).point w) ^ 2)
      ((volume.restrict (Ioc (sInf p.2) (sInf p.2 + l))).prod
        (volume.restrict (baseCube H p))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact (hg.comp_measurePreserving hmp).integrable_sq.integrableOn
  exact integral_prod_symm _ hi

end DrumProof.Grid.Frequency
