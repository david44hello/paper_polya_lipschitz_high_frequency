-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.CompactBasis
public import DrumProof.FreeTrace
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Barrier.Compression
open MeasureTheory Phase
open scoped InnerProductSpace

variable {D H : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (p : Compression D H)

theorem column_bound (v : D) : ‖p.cut p.free v‖^2 ≤ ⟪p.cut p.free v,v⟫_ℝ := by
  rw [p.cut_pair,p.free_value]
  exact pow_le_pow_left₀ (norm_nonneg _) ((p.restriction _).trans (p.contract _)) 2

def operator : D →L[ℝ] D := (p.cut p.free).mkContinuous 1 fun v => by
  rw [one_mul]
  change ‖p.Q (p.R (p.R (p.J v)))‖ ≤ _
  exact (p.restriction _).trans ((p.contract _).trans ((p.contract _).trans_eq (p.norm_ext _)))

theorem operator_positive (v : D) : 0 ≤ ⟪p.operator v,v⟫_ℝ :=
  (sq_nonneg _).trans (p.column_bound v)

theorem operator_symm : p.operator.IsSymmetric := p.cut_symm p.free_symm

theorem compact_operator [CompleteSpace D] {ι : Type} (b : HilbertBasis ι ℝ D)
    {u : ℝ} (h : HasSum (fun i => ⟪p.cut p.free (b i),b i⟫_ℝ) u) :
    IsCompactOperator p.operator :=
  compact_of_columns p.operator_symm b h (fun i => p.column_bound (b i))

end DrumProof.Barrier.Compression

namespace DrumProof.Grid.Frequency
open MeasureTheory Barrier Phase Real
open scoped InnerProductSpace ENNReal

variable {m : ℕ} {S : Set (E m)}

def sectionMetric (hS : MeasurableSet S) :=
  compress (sectionSpace hS).subtypeₗᵢ

theorem free_compact (hS : MeasurableSet S) (hf : volume S ≠ ⊤) :
    IsCompactOperator (sectionMetric hS).operator := by
  have : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨ι,b,_⟩ := exists_hilbertBasis ℝ (sectionSpace hS)
  have := basis_countable b
  exact (sectionMetric hS).compact_operator b (free_trace hS hf b)

private theorem unit_pair {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    (r : ℝ) (v : D) (hv : ‖v‖ = 1) : ⟪r • v,v⟫_ℝ = r := by
  rw [real_inner_smul_left,real_inner_self_eq_norm_sq,hv,one_pow,mul_one]

/-- Both the trace and the diagonalization for the free comparison operator
on a measurable section of finite volume. This includes zero volume. -/
theorem free_basis (hS : MeasurableSet S) (hf : volume S ≠ ⊤) :
    let p := sectionMetric hS
    ∃ (ι : Type) (b : HilbertBasis ι ℝ (sectionSpace hS)) (r : ι → ℝ),
      Countable ι ∧ (∀ i, 0 ≤ r i ∧ r i ≤ 1 ∧ p.cut p.free (b i) = r i • b i) ∧
      HasSum r (π * weyl (m+1) * vol S) := by
  intro p
  obtain ⟨ι,b,h⟩ := compact_basis (free_compact hS hf) p.operator_symm p.operator_positive
  choose r hr he using h
  have he' (i) : p.cut p.free (b i) = r i • b i := he i
  have hh (i) : ⟪p.cut p.free (b i),b i⟫_ℝ = r i := by
    rw [he']
    exact unit_pair _ _ (b.orthonormal.norm_eq_one i)
  have : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  have count := basis_countable b
  refine ⟨ι,b,r,count,fun i => ⟨hr i,?_,he' i⟩,?_⟩
  · have h₁ := p.column_bound (b i)
    rw [hh,he',norm_smul,Real.norm_eq_abs,b.orthonormal.norm_eq_one,mul_one,sq_abs] at h₁
    nlinarith
  have hb : HasSum (fun i => ⟪p.cut p.free (b i),b i⟫_ℝ) (π * weyl (m+1) * vol S) :=
    free_trace hS hf b
  simp_rw [hh] at hb
  exact hb

end DrumProof.Grid.Frequency
