-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.SectionPrice
public import DrumProof.SectionSplit
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

open Barrier Module Phase

variable {m : ℕ} {S D K : Set (E m)}

variable (T : FourierSpace m →ₗ[ℝ] FourierSpace m)
    [FiniteDimensional ℝ (LinearMap.range (T-hemisphere m))]

theorem price_split (hD : MeasurableSet D) (hS : MeasurableSet S) (hf : volume D ≠ ⊤) :
    sectionPrice T hD = sectionPrice T (hD.inter hS) + sectionPrice T (hD.diff hS) := by
  have hv : vol D = vol (D ∩ S) + vol (D \ S) := by
    exact (measureReal_inter_add_sdiff hS hf).symm
  unfold sectionPrice
  dsimp only
  simp_rw [split_pair hD hS]
  rw [Finset.sum_add_distrib,hv]
  ring

theorem price_outside (hs : T.IsSymmetric) (hD : MeasurableSet D) (hS : MeasurableSet S)
    (hf : volume S ≠ ⊤)
    (hout : ∀ x, (sectionMetric hD).Q x = 0 → ⟪T x,x⟫_ℝ ≤ ⟪hemisphere m x,x⟫_ℝ) :
    sectionPrice T (hS.diff hD) ≤ π * weyl (m+1) * vol (S \ D) := by
  have : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨ι,b,_⟩ := exists_hilbertBasis ℝ (sectionSpace (hS.diff hD))
  have := basis_countable b
  have hi : volume (S \ D) ≠ ⊤ := measure_ne_top_of_subset sdiff_subset hf
  refine hasSum_le ?_ (section_price T hs (hS.diff hD) hi b)
    (free_trace (hS.diff hD) hi b)
  intro i
  rw [Compression.cut_pair,Compression.cut_pair]
  exact hout _ (outside_zero hD hS (b i))

/-- The whole trace on S is bounded by the price on D and the free
volume cost outside D. The retained portion of D can be arbitrary. -/
theorem moving_price (ht : Cap T) (hD : MeasurableSet D) (hS : MeasurableSet S)
    (hf : volume D ≠ ⊤) (hg : volume S ≠ ⊤) (hKD : K ⊆ D)
    (hout : ∀ x, (sectionMetric hD).Q x = 0 → ⟪T x,x⟫_ℝ ≤ ⟪hemisphere m x,x⟫_ℝ) :
    sectionPrice T hS ≤ sectionPrice T hD + π * weyl (m+1) * vol (S \ K) := by
  have hh : sectionPrice T (hS.inter hD) = sectionPrice T (hD.inter hS) := by
    exact congrArg (fun p : {U : Set (E m) // MeasurableSet U} =>
      sectionPrice T p.property) (show (⟨S ∩ D,hS.inter hD⟩ : {U : Set (E m) // MeasurableSet U}) =
        ⟨D ∩ S,hD.inter hS⟩ from Subtype.ext (inter_comm _ _))
  rw [price_split T hS hD hg,price_split T hD hS hf,hh]
  apply add_le_add (le_add_of_nonneg_right (section_price_nonneg T ht _ (measure_ne_top_of_subset
    sdiff_subset hf)))
  refine (price_outside T ht.symm hD hS hg hout).trans ?_
  exact mul_le_mul_of_nonneg_left (measureReal_mono (sdiff_subset_sdiff_right hKD)
    (measure_ne_top_of_subset sdiff_subset hg)) (mul_nonneg pi_pos.le (weyl_pos _).le)

end DrumProof.Grid.Frequency
