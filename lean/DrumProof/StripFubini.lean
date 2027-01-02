-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.RowStripVolume
public import DrumProof.PlaneLoss
public import DrumProof.WallDiscard
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

set_option autoImplicit false

variable {n : ℕ} {D : Set (E (n+1))} (hD : MeasurableSet D) (e : sectionSpace hD)
    {H : ℝ}

private theorem strip_prod_integrable (a b : ℝ) (B : Set (E n)) :
    Integrable (fun w : ℝ × E n => (e.val ((firstFrame n).point w))^2)
      ((volume.restrict (Ioc a b)).prod (volume.restrict B)) := by
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  exact ((Lp.memLp e.val).comp_measurePreserving
    ((firstFrame n).measure_preserving (firstAxis_norm n))).integrable_sq.integrableOn

/-- The axial square mass is integrable over the transverse cube. -/
theorem rowStrip_integrableOn (_hH : 0 < H) (p : Row n) (l : ℝ) :
    IntegrableOn (fun z => ∫ t in Ioc (sInf p.2) (sInf p.2 + l),
      (e.val ((firstFrame n).point (t,z)))^2) (baseCube H p) :=
  (strip_prod_integrable hD e (sInf p.2) (sInf p.2 + l) (baseCube H p)).integral_prod_right

/-- Bound the mass on a strip by summing the axial square masses of its rows.
Rows may overlap. -/
theorem rowStrip_restrict_sq_le (_hH : 0 < H) (s : Finset (Row n)) (l : ℝ) :
    ‖sectionRestrict hD (rowStrip_measurable H l s) e‖^2 ≤
      ∑ p ∈ s, ∫ z in baseCube H p, ∫ t in Ioc (sInf p.2) (sInf p.2 + l),
        (e.val ((firstFrame n).point (t,z)))^2 := by
  let f := fun x => (e.val x)^2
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
  have hi (p : Row n) : Integrable ((B p).indicator f) :=
    (Lp.memLp e.val).integrable_sq.indicator (hm p)
  have hn (p : Row n) (x : E (n+1)) : 0 ≤ (B p).indicator f x :=
    indicator_nonneg (fun _ _ => sq_nonneg _) _
  have hs := rowStrip_measurable H l s
  calc
    _ = ∫ x, (rowStrip H l s).indicator f x := by
      change ‖mask hs e.val‖^2 = _
      rw [← real_inner_self_eq_norm_sq,L2.inner_def]
      apply integral_congr_ae
      filter_upwards [mask_ae hs e.val] with x hx
      rw [Real.inner_apply,hx]
      by_cases h : x ∈ rowStrip H l s <;> simp [h,f,sq]
    _ ≤ ∫ x, ∑ p ∈ s, (B p).indicator f x := by
      apply integral_mono ((Lp.memLp e.val).integrable_sq.indicator hs)
        (integrable_finsetSum _ (fun p _ => hi p))
      intro x
      by_cases hx : x ∈ rowStrip H l s
      · obtain ⟨p,hp,hxp⟩ := mem_iUnion₂.mp hx
        rw [indicator_of_mem hx]
        exact (indicator_of_mem (show x ∈ B p from hxp) f).symm.le.trans
          (Finset.single_le_sum (f := fun q => (B q).indicator f x) (fun q _ => hn q x) hp)
      rw [indicator_of_notMem hx]
      exact Finset.sum_nonneg fun p _ => hn p x
    _ = _ := by
      rw [integral_finsetSum _ (fun p _ => hi p)]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [integral_indicator (hm p)]
      unfold B
      rw [((firstFrame n).measure_preserving (firstAxis_norm n)).setIntegral_image_emb hem,
        Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact integral_prod_symm _ (strip_prod_integrable hD e _ _ _)

end DrumProof.Grid.Frequency
