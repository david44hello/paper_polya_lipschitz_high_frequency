-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.LocalPassage
public import DrumProof.SectionCoreMaps
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

open Barrier Module Phase

variable {m : ℕ} {S D K : Set (E m)}

abbrev hemisphere (m : ℕ) : FourierSpace m →ₗ[ℝ] FourierSpace m := (root m).comp (root m)

variable (T : FourierSpace m →ₗ[ℝ] FourierSpace m)
    [FiniteDimensional ℝ (LinearMap.range (T-hemisphere m))]

def sectionPrice (hS : MeasurableSet S) :=
  let D := T-hemisphere m
  let e := stdOrthonormalBasis ℝ (LinearMap.range D)
  π * weyl (m+1) * vol S + ∑ i,
    ⟪(sectionMetric hS).Q (e i).val,(sectionMetric hS).Q (D (e i).val)⟫_ℝ

/-- The trace on a moving section, computed using a single finite
basis for the range of the ambient perturbation. -/
theorem section_price (ht : T.IsSymmetric) (hS : MeasurableSet S) (hf : volume S ≠ ⊤)
    {ι : Type} [Countable ι] (b : HilbertBasis ι ℝ (sectionSpace hS)) :
    HasSum (fun i => ⟪(sectionMetric hS).cut T (b i),b i⟫_ℝ) (sectionPrice T hS) := by
  let p := sectionMetric hS
  let D := T-hemisphere m
  let U := LinearMap.range D
  let e := stdOrthonormalBasis ℝ U
  have hs : D.IsSymmetric := ht.sub p.free_symm
  let Q := p.Q.comp U.subtype
  let R := p.Q.comp (D.comp U.subtype)
  let A := D.rangeRestrict.comp p.J
  have he : ∀ x y, ⟪R x,y⟫_ℝ = ⟪x,A y⟫_ℝ :=
    fun x y => (p.adj _ _).trans (hs x.val (p.J y))
  have htr := packet_cycle b e R Q A he
  refine HasSum.congr_fun ((free_trace hS hf b).add htr) ?_
  intro i
  symm
  change ⟪p.cut p.free (b i),b i⟫_ℝ + ⟪p.cut (T-p.free) (b i),b i⟫_ℝ = ⟪p.cut T (b i),b i⟫_ℝ
  rw [p.cut_pair,p.cut_pair,p.cut_pair,LinearMap.sub_apply,inner_sub_left,add_comm,sub_add_cancel]

theorem section_price_nonneg (ht : Cap T) (hS : MeasurableSet S) (hf : volume S ≠ ⊤) :
    0 ≤ sectionPrice T hS := by
  have : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨ι,b,_⟩ := exists_hilbertBasis ℝ (sectionSpace hS)
  have := basis_countable b
  rw [← (section_price T ht.symm hS hf b).tsum_eq]
  apply tsum_nonneg
  intro i
  rw [Compression.cut_pair]
  exact ht.positive _

theorem section_diagonal (ht : Cap T) (hS : MeasurableSet S) (hf : volume S ≠ ⊤) :
    ∃ (ι : Type) (_ : Countable ι) (b : HilbertBasis ι ℝ (sectionSpace hS)),
      (∀ i, ∃ r : ℝ, 0 ≤ r ∧ (sectionMetric hS).cut T (b i) = r • b i) ∧
      HasSum (fun i => ⟪(sectionMetric hS).cut T (b i),b i⟫_ℝ) (sectionPrice T hS) := by
  have : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let _ : FiniteDimensional ℝ (LinearMap.range (T-(sectionMetric hS).free)) :=
    inferInstanceAs (FiniteDimensional ℝ (LinearMap.range (T-hemisphere m)))
  obtain ⟨ι,b,hb⟩ := coarse_basis (sectionMetric hS) ht (free_compact hS hf)
  have hcount := basis_countable b
  exact ⟨ι,hcount,b,hb,section_price T ht.symm hS hf b⟩

end DrumProof.Grid.Frequency
