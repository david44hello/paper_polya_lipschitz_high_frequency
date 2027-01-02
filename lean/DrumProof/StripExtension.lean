-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.RowStripVolume
public import DrumProof.BarrierStrip
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

set_option autoImplicit false

variable {n : ℕ} {H l : ℝ} {s : Finset (Row n)} {u g : E (n+1) → ℝ}

private theorem strip_fubini (hu : MemLp u 2) (hm : Measurable u) :
    (∀ᵐ z : E n, MemLp (fun t => u ((firstFrame n).point (t,z))) 2) ∧
    ∀ a b : ℝ, Integrable (fun z : E n =>
      ∫ t in Ioc a b, u ((firstFrame n).point (t,z)) ^ 2) := by
  let F := fun x : ℝ × E n => u ((firstFrame n).point x) ^ 2
  have hi : Integrable F (volume.prod volume) :=
    ((firstFrame n).measure_preserving (firstAxis_norm n)).integrable_comp_of_integrable
      hu.integrable_sq
  constructor
  · filter_upwards [hi.prod_left_ae] with z hz
    have h : Measurable (fun t : ℝ => u ((firstFrame n).point (t,z))) :=
      hm.comp ((firstFrame n).continuous_point.measurable.comp
        (measurable_id.prodMk measurable_const))
    exact (memLp_two_iff_integrable_sq h.aestronglyMeasurable).mpr hz
  · intro a b
    have hj : Integrable F ((volume.restrict (Ioc a b)).prod volume) :=
      hi.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
    exact hj.integral_prod_right

/-- Control the sum of the strip masses by the left wall trace and the
axial energy in the same strips, counting each row with its multiplicity. -/
theorem strip_extension (_hH : 0 < H) (hl : 0 < l)
    (hu : MemLp u 2) (hg : MemLp g 2) (hmu : Measurable u) (hmg : Measurable g)
    (hac : ∀ᵐ z : E n, ∀ p ∈ s, z ∈ baseCube H p →
      AbsolutelyContinuousOnInterval (fun t => u ((firstFrame n).point (t,z)))
        (sInf p.2) (sInf p.2 + l))
    (hd : ∀ᵐ z : E n, ∀ᵐ t : ℝ, deriv (fun x => u ((firstFrame n).point (x,z))) t =
      g ((firstFrame n).point (t,z)))
    (hw : Integrable (fun x => u x ^ 2) (leftWalls H s)) :
    (∑ p ∈ s, ∫ z in baseCube H p, ∫ t in Ioc (sInf p.2) (sInf p.2 + l),
      u ((firstFrame n).point (t,z)) ^ 2) ≤
    2*l*(∫ x, u x ^ 2 ∂leftWalls H s) +
      2*l^2*(∑ p ∈ s, ∫ z in baseCube H p, ∫ t in Ioc (sInf p.2) (sInf p.2 + l),
        g ((firstFrame n).point (t,z)) ^ 2) := by
  obtain ⟨huLine,huInt⟩ := strip_fubini hu hmu
  obtain ⟨hgLine,hgInt⟩ := strip_fubini hg hmg
  unfold leftWalls at hw ⊢
  have hf := integrable_finsetSum_measure.mp hw
  rw [integral_finsetSum_measure hf, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p hp => ?_
  have hm : Measurable (fun z : E n => (firstFrame n).point (sInf p.2,z)) :=
    (firstFrame n).continuous_point.measurable.comp (measurable_const.prodMk measurable_id)
  have he : Integrable (fun z : E n => u ((firstFrame n).point (sInf p.2,z)) ^ 2)
      (volume.restrict (baseCube H p)) := (hf p hp).comp_measurable hm
  have hface : (∫ x, u x ^ 2 ∂leftFace H p) =
      ∫ z in baseCube H p, u ((firstFrame n).point (sInf p.2,z)) ^ 2 :=
    integral_map (f := fun x => u x ^ 2) hm.aemeasurable (hf p hp).aestronglyMeasurable
  have hi : Integrable (fun z : E n => ∫ t in Ioc (sInf p.2) (sInf p.2 + l),
      g ((firstFrame n).point (t,z)) ^ 2) (volume.restrict (baseCube H p)) :=
    (hgInt _ _).integrableOn
  rw [hface, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (he.const_mul (2*l)) (hi.const_mul (2*l^2))]
  refine integral_mono_ae (huInt _ _).integrableOn
    ((he.const_mul _).add (hi.const_mul _)) ?_
  have hb : MeasurableSet (baseCube H p) :=
    (cube_open (d := n+1) H (fun i => p.1 i.succ)).measurableSet
  apply (ae_restrict_iff' hb).mpr
  filter_upwards [hac,hd,huLine,hgLine] with z hz hdz huz hgz
  intro hzp
  have hd' : deriv (fun x => u ((firstFrame n).point (x,z))) =ᵐ[volume]
      fun t => g ((firstFrame n).point (t,z)) := hdz
  have h := Barrier.strip_one hl.le (hz p hp hzp) huz (MemLp.ae_eq hd'.symm hgz)
  refine h.trans_eq ?_
  have heq : (∫ t in Ioc (sInf p.2) (sInf p.2 + l),
      deriv (fun x => u ((firstFrame n).point (x,z))) t ^ 2) =
      ∫ t in Ioc (sInf p.2) (sInf p.2 + l), g ((firstFrame n).point (t,z)) ^ 2 :=
    integral_congr_ae ((ae_restrict_of_ae hd').mono fun _ ht => congrArg (· ^ 2) ht)
  rw [heq]

end DrumProof.Grid.Frequency
