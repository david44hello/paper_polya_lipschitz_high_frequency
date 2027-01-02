-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.SlabVolume
public import DrumProof.RowRange
public import DrumProof.RowSlices
public import DrumProof.RowSwap
public import DrumProof.CoverReduction
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

open Module Barrier

variable {n : ℕ} {F : Set (E (n+2))} {e : E (n+2)} {f : Frame e}
    {H α t η : ℝ} {s : Finset (Row n)} {k : ℕ → ℤ} {N : ℕ}

theorem switched_sum {Q : Set (ℝ × E (n+1))}
    (hQ : MeasurableSet Q) (hfin : volume Q ≠ ⊤) (hH : 0 < H)
    (hk : Function.Injective k) (N : ℕ) (U : ℕ → Set (E (n+1)))
    (hs : ∀ i, ∀ y ∈ slabBand H (k i), {v | switchAxes n (y,v) ∈ Q} = U i) :
    ∑ i ∈ Finset.range N, H * vol (U i) ≤ volume.real Q := by
  have he := (switch_measure n).measure_preimage hQ.nullMeasurableSet
  exact (sum_bound (hQ.preimage (switch_measure n).measurable) (he.trans_ne hfin)
    hH k (slabBand_disjoint hH hk) N U (fun i _ => hs i)).trans_eq (congrArg ENNReal.toReal he)

theorem base_total (hs : (s : Set (Row n)) = longRows F f H α)
    (hF : Drum F) (he : ‖e‖ = 1) (hH : 0 < H) (ha : 0 < α) (ha' : α ≤ 1/2)
    (hk : Function.Injective k) (N : ℕ) :
    ∑ i ∈ Finset.range N, H * vol (baseRegion H (slabRows s (k i))) ≤
      volume.real (longPart F f H α) :=
  switched_sum (longPart_measurable hF.1 f hH ha) (long_finite hF he f hH ha ha') hH hk N _
    (fun _ _ hy => longPart_slice_eq_baseRegion hs hH (switchAxes n) (switch_point n) hy)

theorem across_slice (hs : (s : Set (Row n)) = longRows F f H α) (hH : 0 < H)
    (j : Fin n) {l : ℤ} {y : ℝ} (hy : y ∈ slabBand H l) :
    let v := H • EuclideanSpace.single j.succ (1:ℝ)
    let K := baseRegion H (slabRows s l)
    {u | switchAxes n (y,u) ∈ across (d := n+2) v (longPart F f H α)} = shift K v := by
  intro v K
  have hx := longPart_slice_eq_baseRegion hs hH (switchAxes n) (switch_point n) hy
  rw [shift_preimage]
  ext u
  change switchAxes n (y,u) - (0,v) ∈ longPart F f H α ↔ u + -v ∈ K
  rw [← switch_shift n j H,← sub_eq_add_neg]
  have hv : (y,u) - (0,v) = (y,u-v) := Prod.ext (sub_zero y) rfl
  change switchAxes n ((y,u) - (0,v)) ∈ longPart F f H α ↔ _
  rw [hv]
  exact Set.ext_iff.mp hx (u-v)

theorem faces_total (hs : (s : Set (Row n)) = longRows F f H α)
    (hF : Drum F) (he : ‖e‖ = 1) (hH : 0 < H) (ha : 0 < α) (ha' : α ≤ 1/2)
    (hk : Function.Injective k) (N : ℕ) :
    ∑ i ∈ Finset.range N, H * faceCost H (slabRows s (k i)) ≤ jumps F f H α := by
  let L := longPart F f H α
  have hm : MeasurableSet L := longPart_measurable hF.1 f hH ha
  have hl : volume L ≠ ⊤ := long_finite hF he f hH ha ha'
  let P := fun j : Fin (n+1) =>
    volume.real (L ∆ across (d := n+2) (H • EuclideanSpace.single j 1) L)
  change _ ≤ ∑ j : Fin (n+1), P j
  rw [Fin.sum_univ_succ]
  refine le_add_of_nonneg_of_le measureReal_nonneg ?_
  simp only [faceCost,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j _
  let v := H • EuclideanSpace.single j.succ (1:ℝ)
  have hu : MeasurableSet (across (d := n+2) v L) :=
    hm.preimage (measurable_id.sub measurable_const)
  have hf : volume (L ∆ across (d := n+2) v L) ≠ ⊤ := by
    rw [symmDiff_def]
    exact measure_union_ne_top (measure_ne_top_of_subset sdiff_subset hl)
      (measure_ne_top_of_subset sdiff_subset ((across_vol (d := n+2) v hm).trans_ne hl))
  refine switched_sum (hm.symmDiff hu) hf hH hk N
    (fun i => baseRegion H (slabRows s (k i)) ∆ shift (baseRegion H (slabRows s (k i))) v) ?_
  intro i y hy
  have h₁ := longPart_slice_eq_baseRegion hs hH (switchAxes n) (switch_point n) hy
  have h₂ := across_slice hs hH j hy
  change {u | switchAxes n (y,u) ∈ L} ∆
    {u | switchAxes n (y,u) ∈ across (d := n+2) v L} = _
  exact congrArg₂ (· ∆ ·) h₁ h₂

end DrumProof.Grid.Frequency
