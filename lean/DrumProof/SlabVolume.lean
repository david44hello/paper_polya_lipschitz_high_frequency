-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.RowFamily
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter
open scoped ENNReal

set_option autoImplicit false

variable {n : ℕ} {Q : Set (ℝ × E (n+1))} {H : ℝ}

/-- Tonelli gives the total volume by integrating the real volumes of the fibers. -/
theorem fiber_volume (hQ : MeasurableSet Q) (hfin : volume Q ≠ ⊤) :
    Integrable (fun y : ℝ => vol {v | (y,v) ∈ Q}) ∧
      (∫ y : ℝ, vol {v | (y,v) ∈ Q}) = volume.real Q := by
  let g : ℝ → ℝ≥0∞ := fun y => volume {v | (y,v) ∈ Q}
  have hm : Measurable g := measurable_measure_prodMk_left hQ
  have he : (∫⁻ y, g y) = volume Q := (Measure.prod_apply hQ).symm
  have hi := he.trans_ne hfin
  refine ⟨integrable_toReal_of_lintegral_ne_top hm.aemeasurable hi, ?_⟩
  exact (integral_toReal hm.aemeasurable (ae_lt_top hm hi)).trans (congrArg ENNReal.toReal he)

/-- The selected disjoint slabs account for at most the volume of the whole set. -/
theorem sum_fiber_integral_le (hQ : MeasurableSet Q) (hfin : volume Q ≠ ⊤)
    (k : ℕ → ℤ) (hdis : ∀ i j, i ≠ j → Disjoint (slabBand H (k i)) (slabBand H (k j)))
    (N : ℕ) :
    ∑ i ∈ Finset.range N, ∫ y in Ioc (H*k i) (H*(k i+1)), vol {v | (y,v) ∈ Q} ≤
      volume.real Q := by
  obtain ⟨hi,he⟩ := fiber_volume hQ hfin
  let S := fun i => slabBand H (k i)
  calc
    _ = ∑ i ∈ Finset.range N, ∫ y in S i, vol {v | (y,v) ∈ Q} :=
      Finset.sum_congr rfl fun _ _ => integral_Ioc_eq_integral_Ioo
    _ = ∫ y in ⋃ i ∈ Finset.range N, S i, vol {v | (y,v) ∈ Q} :=
      (integral_biUnion_finset (Finset.range N) (s := S) (fun _ _ => measurableSet_Ioo)
        (fun i _ j _ hij => hdis i j hij) (fun _ _ => hi.integrableOn)).symm
    _ ≤ ∫ y : ℝ, vol {v | (y,v) ∈ Q} :=
      setIntegral_le_integral hi (Eventually.of_forall fun _ => vol_nonneg _)
    _ = volume.real Q := he

/-- A constant fiber on each open band contributes its volume times the band width. -/
theorem sum_bound (hQ : MeasurableSet Q) (hfin : volume Q ≠ ⊤) (hH : 0 < H)
    (k : ℕ → ℤ) (hdis : ∀ i j, i ≠ j → Disjoint (slabBand H (k i)) (slabBand H (k j)))
    (N : ℕ) (U : ℕ → Set (E (n+1)))
    (hfiber : ∀ i < N, ∀ y ∈ slabBand H (k i), {v | (y,v) ∈ Q} = U i) :
    ∑ i ∈ Finset.range N, H * vol (U i) ≤ volume.real Q := by
  refine le_trans (le_of_eq ?_) (sum_fiber_integral_le hQ hfin k hdis N)
  refine Finset.sum_congr rfl fun i hi => ?_
  have hw : H*(k i+1) - H*k i = H := by ring
  rw [integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun (g := fun _ => vol (U i)) measurableSet_Ioo
      (fun y hy => congrArg vol (hfiber i (Finset.mem_range.mp hi) y hy)),
    setIntegral_const,volume_real_Ioo_of_le (sub_nonneg.mp (hH.le.trans hw.ge)),
    hw,smul_eq_mul]

end DrumProof.Grid.Frequency
