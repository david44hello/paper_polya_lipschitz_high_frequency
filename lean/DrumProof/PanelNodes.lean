-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.PanelQuadrature
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open MeasureTheory Set Filter Real Module

def moment (n : ℕ) (x : ℝ) : Fin (n+1) → ℝ := fun i => x ^ i.val

def choices (k : ℕ) : Set ((Fin k → ℝ) × (Fin k → ℝ)) :=
  (Icc 1 2) ×ˢ ((Icc 0 1) ∩ {w | ∑ i, w i = 1})

def momentRange (n k : ℕ) :=
  (fun p : (Fin k → ℝ) × (Fin k → ℝ) =>
    ∑ i, p.2 i • moment n (p.1 i)) '' choices k

theorem range_compact (n k : ℕ) : IsCompact (momentRange n k) := by
  have hh : IsCompact (choices k) :=
    isCompact_Icc.prod (isCompact_Icc.inter_right (isClosed_eq (by fun_prop) continuous_const))
  have hm : Continuous (moment n) := continuous_pi fun i => continuous_id.pow i.val
  exact hh.image (by fun_prop)

theorem moment_carath (n : ℕ) :
    convexHull ℝ (moment n '' Icc 1 2) ⊆ ⋃ k ∈ Iic (n+2), momentRange n k := by
  intro x hx
  obtain ⟨ι,hι,z,w,hz,hi,hw,h₁,h₂⟩ := eq_pos_convex_span_of_mem_convexHull hx
  have hc : Fintype.card ι ≤ n+2 := by
    have h := hi.card_le_finrank_succ.trans
      (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    simpa [finrank_pi] using h
  let k := Fintype.card ι
  let e := (Fintype.equivFin ι).symm
  choose t ht he using fun i => hz (mem_range_self i)
  refine mem_iUnion₂.mpr ⟨k,hc,⟨(t ∘ e,w ∘ e),?_,?_⟩⟩
  · have hu (i) : w i ≤ 1 := (Finset.single_le_sum (f := w)
      (fun j _ => (hw j).le) (Finset.mem_univ i)).trans_eq h₁
    exact ⟨⟨fun i => (ht (e i)).1,fun i => (ht (e i)).2⟩,
      ⟨fun i => (hw (e i)).le,fun i => hu (e i)⟩,(e.sum_comp w).trans h₁⟩
  dsimp only [Function.comp_apply]
  simp_rw [he]
  exact (e.sum_comp (fun i => w i • z i)).trans h₂

theorem moment_rule (n : ℕ) :
    ∃ k ≤ n+2, ∃ x w : Fin k → ℝ, (∀ i, x i ∈ Icc (1:ℝ) 2) ∧ (∀ i, 0 ≤ w i) ∧
      (∑ i, w i = 1) ∧ ∀ j ≤ n, (∑ i, w i * x i ^ j) = ∫ t in Ioc (1:ℝ) 2, t^j := by
  let ν := volume.restrict (Ioc (1:ℝ) 2)
  have : IsProbabilityMeasure ν := ⟨by simp [ν]; norm_num⟩
  have hc : IsCompact (⋃ k ∈ Iic (n+2), momentRange n k) :=
    (finite_Iic _).isCompact_biUnion (fun k _ => range_compact _ _)
  have hm : Continuous (moment n) := continuous_pi fun i => continuous_id.pow i.val
  have hi : Integrable (moment n) ν :=
    hm.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have he : (∫ t, moment n t ∂ν) ∈ closure (convexHull ℝ (moment n '' Icc 1 2)) := by
    refine (convex_convexHull ℝ _).closure.integral_mem isClosed_closure ?_ hi
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    exact subset_closure (subset_convexHull ℝ _ (mem_image_of_mem _ (Ioc_subset_Icc_self ht)))
  obtain ⟨k,hk,⟨x,w⟩,hh,h⟩ := mem_iUnion₂.mp (closure_minimal (moment_carath n) hc.isClosed he)
  refine ⟨k,hk,x,w,fun i => ⟨hh.1.1 i,hh.1.2 i⟩,fun i => hh.2.1.1 i,hh.2.2,?_⟩
  intro j hj
  let i : Fin (n+1) := ⟨j,by omega⟩
  let L : (Fin (n+1) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hl := congrArg L h
  dsimp only at hl
  rw [map_sum,← L.integral_comp_comm hi] at hl
  simp only [map_smul,smul_eq_mul] at hl
  exact hl

theorem polynomial_rule (n : ℕ) :
    ∃ k ≤ n+2, ∃ x w : Fin k → ℝ, (∀ i, x i ∈ Icc (1:ℝ) 2) ∧ (∀ i, 0 ≤ w i) ∧
      (∑ i, w i = 1) ∧ ∀ P : Polynomial ℝ, P.natDegree ≤ n →
      (∑ i, w i * P.eval (x i)) = ∫ t in Ioc (1:ℝ) 2, P.eval t := by
  obtain ⟨k,hk,x,w,hx,hw,hs,h⟩ := moment_rule n
  refine ⟨k,hk,x,w,hx,hw,hs,?_⟩
  intro P hp
  have hi j : IntegrableOn (fun t => P.coeff j * t^j) (Ioc (1:ℝ) 2) :=
    (show Continuous (fun t : ℝ => P.coeff j * t^j) by fun_prop).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  simp_rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp),Finset.mul_sum]
  rw [Finset.sum_comm,integral_finsetSum _ (fun i _ => hi i)]
  apply Finset.sum_congr rfl
  intro j hj
  rw [integral_const_mul,← h j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)),Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Positive quadrature with nodes independent of the real parameter y.
The estimate is uniform over the entire real line. -/
theorem uniform_panel (n : ℕ) :
    ∃ k ≤ n+2, ∃ x w : Fin k → ℝ, (∀ i, x i ∈ Icc (1:ℝ) 2) ∧ (∀ i, 0 ≤ w i) ∧
      (∑ i, w i = 1) ∧ ∀ y : ℝ,
      |(∫ t in Ioc (1:ℝ) 2, ratKernel y t) - ∑ i, w i * ratKernel y (x i)| ≤
        336*(2/3:ℝ)^(n+1) := by
  obtain ⟨k,hk,x,w,hx,hw,hs,h⟩ := polynomial_rule n
  exact ⟨k,hk,x,w,hx,hw,hs,panel_error hx hw hs h⟩

end DrumProof.Grid.Frequency
