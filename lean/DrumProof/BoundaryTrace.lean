-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.SectionPrice
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open MeasureTheory Real Phase
open scoped ENNReal InnerProductSpace

set_option autoImplicit false

variable {m : ℕ} {S : Set (E m)}
    (T : FourierSpace m →ₗ[ℝ] FourierSpace m)
    [FiniteDimensional ℝ (LinearMap.range (T-hemisphere m))]
    (ht : T.IsSymmetric) (ε : ℝ) {ι : Type} [Fintype ι] (p : ι → FourierSpace m)
    (hT : ∀ x y, ⟪T x,y⟫_ℝ = ⟪hemisphere m x,y⟫_ℝ - ε * ∑ i, ⟪p i,x⟫_ℝ * ⟪p i,y⟫_ℝ)

include ht hT

/-- Each packet contributes ε times its squared restricted norm to the trace difference. -/
theorem boundary_trace (hS : MeasurableSet S) (hf : volume S ≠ ⊤) :
    sectionPrice T hS = π * weyl (m+1) * vol S - ε * ∑ i, ‖(sectionMetric hS).Q (p i)‖^2 := by
  have : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨κ,b,_⟩ := exists_hilbertBasis ℝ (sectionSpace hS)
  have := basis_countable b
  let q := sectionMetric hS
  have hs : HasSum (fun k => ∑ i, ⟪p i,q.J (b k)⟫_ℝ * ⟪p i,q.J (b k)⟫_ℝ)
      (∑ i, ‖q.Q (p i)‖^2) := by
    refine hasSum_sum fun i _ => ?_
    refine (b.hasSum_norm_inner_sq (q.Q (p i))).congr_fun ?_
    intro k
    rw [Real.norm_eq_abs,sq_abs,real_inner_comm (q.Q (p i)),q.adj,sq]
  apply (section_price T ht hS hf b).unique
  refine ((free_trace hS hf b).sub (hs.mul_left ε)).congr_fun ?_
  intro k
  rw [q.cut_pair,hT,← q.cut_pair]
  rfl

/-- A uniform lower bound on the restricted mass of the good packets suffices. -/
theorem boundary_trace_le (hS : MeasurableSet S) (hf : volume S ≠ ⊤) (hε : 0 ≤ ε)
    (i : Finset ι) {pstar : ℝ} (hi : ∀ j ∈ i, pstar ≤ ‖(sectionMetric hS).Q (p j)‖^2) :
    sectionPrice T hS ≤ π * weyl (m+1) * vol S - ε * pstar * i.card := by
  rw [boundary_trace T ht ε p hT hS hf,mul_assoc ε pstar]
  refine sub_le_sub_left (mul_le_mul_of_nonneg_left ?_ hε) _
  calc
    pstar * i.card = ∑ _j ∈ i, pstar := by rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
    _ ≤ ∑ j ∈ i, ‖(sectionMetric hS).Q (p j)‖^2 := Finset.sum_le_sum hi
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ i)
      fun _ _ _ => sq_nonneg _

end DrumProof.Grid.Frequency
