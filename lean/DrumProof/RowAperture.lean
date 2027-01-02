-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.RowDifference
public import DrumProof.RowOpenings
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

open Module Barrier

variable {n : ℕ} {F : Set (E (n+2))} {e : E (n+2)} {f : Frame e}
    {H α t η : ℝ} {s : Finset (Row n)} {k : ℕ → ℤ} {N : ℕ}

theorem switch_frame (f : Frame e) (he : ‖e‖ = 1) (y : ℝ) (v : E (n+1)) :
    f.point (switchAxes n (y,v)) = (f.swap he (firstAxis_norm n)).point (y,v) := by
  obtain ⟨⟨x,z⟩,rfl⟩ := (firstFrame n).point_surjective (firstAxis_norm n) v
  rw [switch_point]
  exact (f.swap_point he (firstAxis_norm n) (firstFrame n) x y z).symm

theorem row_aperture (hs : (s : Set (Row n)) = longRows F f H α)
    (hF : Drum F) (_hb : Bornology.IsBounded F) (he : ‖e‖ = 1)
    (hH : 0 < H) (ha : 0 < α) (ha' : α ≤ 1/2)
    (hk : Function.Injective k) (N : ℕ)
    (w : ℕ → WallSection (n+1) t η)
    (hcore : ∀ i, (w i).K =ᵐ[volume] baseRegion H (slabRows s (k i)))
    (hz : ∀ i, (w i).σ.real (w i).K = 0)
    (hσ : ∀ i, (w i).σ ≤ ∑ p ∈ slabRows s (k i), leftFace H p) :
    (∑ i ∈ Finset.range N, openingVolume F (f.swap he (firstAxis_norm n))
      (H*k i) (H*(k i+1)) (w i)) ≤ discrepancy F f H α +
      ∑ i ∈ Finset.range N, ∑ p ∈ slabRows s (k i), occupied F f H p.1 (sInf p.2) := by
  let g := f.swap he (firstAxis_norm n)
  have hg : ‖f.trans (firstAxis n)‖ = 1 := (f.trans.norm_map _).trans (firstAxis_norm n)
  let A := f.point ⁻¹' F
  let L := longPart F f H α
  let Q := (switchAxes n) ⁻¹' (A \ L)
  have hm : MeasurableSet A := hF.1.measurableSet.preimage f.continuous_point.measurable
  have hu : MeasurableSet L := longPart_measurable hF.1 f hH ha
  have hf : volume A ≠ ⊤ :=
    ((f.measure_preserving he).measure_preimage hF.1.measurableSet.nullMeasurableSet).trans_ne hF.2.2
  have hl : volume L ≠ ⊤ := long_finite hF he f hH ha ha'
  have hQ : MeasurableSet Q := (hm.diff hu).preimage (switch_measure n).measurable
  have hv : volume Q = volume (A \ L) :=
    (switch_measure n).measure_preimage (hm.diff hu).nullMeasurableSet
  have ht : volume Q ≠ ⊤ := hv.trans_ne (measure_ne_top_of_subset sdiff_subset hf)
  have hd : volume.real Q ≤ discrepancy F f H α := by
    have h₀ : volume (A ∆ L) ≠ ⊤ := by
      rw [symmDiff_def]
      exact measure_union_ne_top (measure_ne_top_of_subset sdiff_subset hf)
        (measure_ne_top_of_subset sdiff_subset hl)
    refine (congrArg ENNReal.toReal hv).trans_le (measureReal_mono ?_ h₀)
    rw [symmDiff_def]
    exact subset_union_left
  let v := fun y : ℝ => vol {x | (y,x) ∈ Q}
  have hsum := sum_fiber_integral_le hQ ht k (slabBand_disjoint hH hk) N
  refine le_trans ?_ (add_le_add (hsum.trans hd) le_rfl)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  let I := Ioc (H*k i) (H*(k i+1))
  let U := (w i).K
  let p (y) := (w i).σ.real (U ∪ sectionAt F g y)
  have hp : IntegrableOn p I := row_openings_integrable hF.1 g (w i).coreOpen (w i).σ _ _
  have hpCost : (∫ y in I, p y) ≤ ∑ r ∈ slabRows s (k i), occupied F f H r.1 (sInf r.2) :=
    row_openings_le hF.1 f he (fun _ hr => (Finset.mem_filter.mp hr).2) (w i).coreOpen
      (hz i) (hσ i)
  have hv' : IntegrableOn v I := (fiber_volume hQ ht).1.integrableOn
  refine le_trans ?_ (add_le_add le_rfl hpCost)
  change (∫ y in I, opened F g U (w i).σ y) ≤ (∫ y in I, v y) + ∫ y in I, p y
  rw [← integral_add hv' hp]
  apply le_of_eq
  unfold I
  rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro y hy
  apply congrArg (· + p y)
  have h₀ : {x | (y,x) ∈ Q} = sectionAt F g y \ baseRegion H (slabRows s (k i)) := by
    rw [← longPart_slice_eq_baseRegion hs hH (switchAxes n) (switch_point n) hy]
    ext x
    change (f.point (switchAxes n (y,x)) ∈ F ∧ _) ↔ (g.point (y,x) ∈ F ∧ _)
    rw [switch_frame f he]
    rfl
  unfold v
  rw [h₀]
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [hcore i] with x hx
  have hx' : x ∈ U ↔ x ∈ baseRegion H (slabRows s (k i)) := hx
  simp only [Set.mem_sdiff,Set.mem_union,hx']
  tauto

end DrumProof.Grid.Frequency
