-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Phase
open Set Filter Module
open scoped Topology InnerProductSpace

variable {ι Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- No enumeration of a spectral family is necessary. At a small threshold ρ, the cost
ρ times the number of modes at least ρ/2 goes to zero, even with N extra vectors. -/
theorem spectral_lists {m : ι → ℝ} (hn : ∀ i, 0 ≤ m i) (hs : Summable m)
    (N : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∃ S : Finset ι, (∀ i ∉ S, m i < ρ/2) ∧
      ρ * ((N : ℝ) + S.card) < δ := by
  classical
  obtain ⟨T,hT⟩ := (hs.hasSum.eventually
    (lt_mem_nhds (show (∑' i, m i)-δ/4 < ∑' i, m i by linarith))).exists
  change (∑' i, m i)-δ/4 < ∑ i ∈ T, m i at hT
  have hlim : Tendsto (fun ρ : ℝ => ρ * ((N:ℝ) + T.card)) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun ρ : ℝ => ρ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using ht.mul_const ((N:ℝ) + T.card)
  filter_upwards [self_mem_nhdsWithin,hlim.eventually_lt_const (half_pos hd)] with ρ hp hρ
  have he := hs.tendsto_cofinite_zero.eventually_lt_const (half_pos (show 0 < ρ from hp))
  have hf : {i | ¬ m i < ρ/2}.Finite := he
  let S := hf.toFinset
  have hiff (i) : i ∈ S ↔ ¬m i < ρ/2 := by simp only [S,Finite.mem_toFinset,mem_ofPred]
  refine ⟨S,fun i hi => not_not.mp (mt (hiff i).mpr hi),?_⟩
  have small : (∑ i ∈ S \ T, m i) + ∑ i ∈ T, m i ≤ ∑' i, m i := by
    rw [← Finset.sum_union Finset.sdiff_disjoint]
    exact hs.sum_le_tsum _ (fun i _ => hn i)
  have low : ∑ _ ∈ S \ T, ρ/2 ≤ ∑ i ∈ S \ T, m i :=
    Finset.sum_le_sum fun i hi => le_of_not_gt ((hiff i).mp (Finset.mem_sdiff.mp hi).1)
  rw [Finset.sum_const,nsmul_eq_mul] at low
  have hcard : (S.card : ℝ) ≤ T.card + ((S \ T).card : ℝ) := by
    exact_mod_cast (show S.card ≤ T.card + (S \ T).card by
      have h := Finset.card_union_le T (S \ T)
      rw [Finset.union_sdiff_self_eq_union] at h
      exact (Finset.card_le_card Finset.subset_union_right).trans h)
  linarith only [small,hT,hρ,low,mul_le_mul_of_nonneg_left hcard (show 0 ≤ ρ from le_of_lt hp)]

variable (b : HilbertBasis ι ℝ Y) {B : Y →ₗ[ℝ] Y} {m : ι → ℝ}
    (hb : B.IsSymmetric) (hm : ∀ i, B (b i) = m i • b i)

include hb hm in
/-- Exact truncation in a metric eigenbasis, controlling the error in operator norm. -/
theorem spectral_truncate (hn : ∀ i, 0 ≤ m i) (S : Finset ι)
    {ρ : ℝ} (hρ : 0 < ρ) (hs : ∀ i ∉ S, m i < ρ/2) (x : Y) :
    ‖B x - ∑ i ∈ S, ⟪b i,x⟫_ℝ • (m i • b i)‖ ≤ ρ/2*‖x‖ := by
  classical
  let y := B x - ∑ i ∈ S, ⟪b i,x⟫_ℝ • (m i • b i)
  have hh (i) : ‖⟪b i,y⟫_ℝ‖^2 ≤ (ρ/2)^2 * ‖⟪b i,x⟫_ℝ‖^2 := by
    unfold y
    rw [inner_sub_right,← hb,hm,real_inner_smul_left,inner_sum]
    simp only [real_inner_smul_right,orthonormal_iff_ite.mp b.orthonormal,mul_ite,mul_one,
      mul_zero,Finset.sum_ite_eq]
    by_cases hi : i ∈ S
    · simp [hi,mul_comm]
      positivity
    simp only [hi,ite_false,sub_zero,norm_mul,mul_pow,
      Real.norm_eq_abs,abs_of_nonneg (hn i)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hn i) (hs i hi).le 2) (sq_nonneg _)
  have hr := hasSum_le hh (b.hasSum_norm_inner_sq y)
    ((b.hasSum_norm_inner_sq x).mul_left ((ρ/2)^2))
  rw [← mul_pow] at hr
  exact le_of_sq_le_sq hr (by positivity)

end DrumProof.Phase
