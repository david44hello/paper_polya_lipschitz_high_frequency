-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Phase
open Module Filter Set Submodule
open scoped InnerProductSpace Topology

variable {Y ι : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

private theorem budget {a d : ι → ℝ} {u v w : ℝ} (ha : HasSum a u) (hd : HasSum d v)
    (S : Finset ι) (h₀ : ∀ i ∈ S, a i = 0) (h : ∀ i ∉ S, a i ≤ d i * w) :
    u ≤ (v - ∑ i ∈ S, d i) * w := by
  classical
  let f := fun i => if i ∈ S then d i else 0
  have hf : HasSum f (∑ i ∈ S, f i) :=
    hasSum_sum_of_ne_finset_zero fun i hi => by simp [f,hi]
  have he : (∑ i ∈ S, f i) = ∑ i ∈ S, d i :=
    Finset.sum_congr rfl fun i hi => by simp [f,hi]
  rw [he] at hf
  apply hasSum_le _ ha ((hd.sub hf).mul_right w)
  intro i
  by_cases hi : i ∈ S
  · simp [h₀ i hi,f,hi]
  simpa [f,hi] using h i hi

theorem residual_norm {T : Y →L[ℝ] Y} (ht : T.IsSymmetric)
    (b : HilbertBasis ι ℝ Y) {d : ι → ℝ} {v : ℝ}
    (hd : HasSum d v) (hb : ∀ i, ‖T (b i)‖^2 ≤ d i)
    (S : Finset ι) (x : Y) :
    let W := span ℝ (b '' (S : Set ι))
    let _ : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (S.finite_toSet.image _)
    ‖T x - W.starProjection (T x)‖^2 ≤ (v - ∑ i ∈ S, d i) * ‖x‖^2 := by
  intro W hW
  apply budget (b.hasSum_norm_inner_sq _) hd
  · intro i hi
    have hw : b i ∈ W := subset_span ⟨i,hi,rfl⟩
    rw [real_inner_comm,Submodule.starProjection_inner_eq_zero _ _ hw,norm_zero]
    norm_num
  intro i hi
  have ho : b i ∈ Wᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    induction hw using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨j,hj,rfl⟩ := h
      have hn : j ≠ i := fun he => hi (he ▸ hj)
      exact b.orthonormal.2 hn
    | zero => exact inner_zero_left _
    | add u v _ _ hu hv =>
      rw [inner_add_left,hu,hv,add_zero]
    | smul c u _ hu => rw [real_inner_smul_left,hu,mul_zero]
  have hz := (Submodule.mem_orthogonal' _ _).mp ho _ (W.starProjection_apply_mem (T x))
  rw [inner_sub_right,hz,sub_zero,← show ⟪T (b i),x⟫_ℝ = ⟪b i,T x⟫_ℝ from ht (b i) x]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℝ) (T (b i)) x) 2).trans
    (by rw [mul_pow]; exact mul_le_mul_of_nonneg_right (hb i) (sq_nonneg _))

/-- A summable diagonal bound produces finite-rank approximations before any
choice of eigenvectors. It is enough to control the squares of column norms. -/
theorem compact_of_columns [CompleteSpace Y] {T : Y →L[ℝ] Y} (ht : T.IsSymmetric)
    (b : HilbertBasis ι ℝ Y) {d : ι → ℝ} {v : ℝ}
    (hd : HasSum d v) (hb : ∀ i, ‖T (b i)‖^2 ≤ d i) : IsCompactOperator T := by
  have hc : IsClosed {B : Y →L[ℝ] Y | IsCompactOperator B} := isClosed_setOfPred_isCompactOperator
  apply hc.closure_subset
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨S,hS⟩ := (hd.eventually
    (lt_mem_nhds (show v - (ε/2)^2 < v by nlinarith))).exists
  change v - (ε/2)^2 < ∑ i ∈ S, d i at hS
  let W := span ℝ (b '' (S : Set ι))
  have hw : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ
    (S.finite_toSet.image _)
  let B := W.starProjection.comp T
  have ha : IsCompactOperator B :=
    (isCompactOperator_of_locallyCompactSpace_dom (W.orthogonalProjectionOnto.comp T)).clm_comp
      W.subtypeL
  refine ⟨B,ha,?_⟩
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  change ‖T x - W.starProjection (T x)‖ ≤ _
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  exact (residual_norm ht b hd hb S x).trans
    (mul_le_mul_of_nonneg_right (by linarith only [hS]) (sq_nonneg _))

end DrumProof.Phase
