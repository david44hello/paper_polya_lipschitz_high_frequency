-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.SpectralCut
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Phase
open Set Filter Module
open scoped Topology InnerProductSpace

variable {ι Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

private theorem replace_columns (b : HilbertBasis ι ℝ Y) (m : ι → ℝ)
    (V : Submodule ℝ Y) (hd : Dense (V : Set Y)) (S : Finset ι)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ w : ι → Y, (∀ i, w i ∈ V) ∧ ∀ x : Y,
      ‖(∑ i ∈ S, ⟪b i,x⟫_ℝ • (m i • b i)) - ∑ i ∈ S, ⟪b i,x⟫_ℝ • w i‖ ≤ ρ/2 * ‖x‖ := by
  let δ := ρ/2 / ((S.card:ℝ)+1)
  have hδ : 0 < δ := by unfold δ; positivity
  choose w hw hw' using fun i => Metric.mem_closure_iff.mp (hd (m i • b i)) δ hδ
  refine ⟨w,hw,?_⟩
  intro x
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have h (i) : ‖⟪b i,x⟫_ℝ • (m i • b i) - ⟪b i,x⟫_ℝ • w i‖ ≤ ‖x‖ * δ := by
    rw [← smul_sub,norm_smul,← dist_eq_norm]
    have hl : ‖⟪b i,x⟫_ℝ‖ ≤ ‖x‖ := by
      simpa [b.orthonormal.1 i] using norm_inner_le_norm (𝕜 := ℝ) (b i) x
    exact mul_le_mul hl (hw' i).le dist_nonneg (norm_nonneg _)
  refine (Finset.sum_le_sum (s := S) fun i _ => h i).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  have h₁ : δ * (S.card:ℝ) ≤ ρ/2 := by
    have ht : δ * ((S.card:ℝ)+1) = ρ/2 := div_mul_cancel₀ _ (by positivity)
    linarith
  linarith only [mul_le_mul_of_nonneg_right h₁ (norm_nonneg x)]

/-- Simultaneously preserve the finite nodal span and approximate the metric in norm.
Every sufficiently small threshold works, allowing one common shift at all cuts. -/
theorem enlargement (b : HilbertBasis ι ℝ Y) {B : Y →ₗ[ℝ] Y} (hb : B.IsSymmetric)
    {m : ι → ℝ} (hn : ∀ i, 0 ≤ m i) (hm : ∀ i, B (b i) = m i • b i) (hs : Summable m)
    (V : Submodule ℝ Y) (hd : Dense (V : Set Y))
    (W : Submodule ℝ Y) [FiniteDimensional ℝ W] (hw : W ≤ V)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∃ U : Submodule ℝ Y, ∃ _ : FiniteDimensional ℝ U,
      W ≤ U ∧ U ≤ V ∧ ρ * finrank ℝ U < δ ∧
        ∀ x, ‖B x - U.starProjection (B x)‖ ≤ ρ * ‖x‖ := by
  classical
  filter_upwards [self_mem_nhdsWithin,spectral_lists hn hs (finrank ℝ W) hδ] with ρ hρ hS
  change 0 < ρ at hρ
  obtain ⟨S,hsmall,hcard⟩ := hS
  obtain ⟨w,hw',herr⟩ := replace_columns b m V hd S hρ
  let T := Submodule.span ℝ (↑(S.image w) : Set Y)
  let U := W ⊔ T
  have hTV : T ≤ V := by
    apply Submodule.span_le.mpr
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact hw' i
  refine ⟨U,inferInstance,le_sup_left,sup_le hw hTV,?_,?_⟩
  · have ht : finrank ℝ T ≤ S.card :=
      (finrank_span_finset_le_card (R := ℝ) (S.image w)).trans Finset.card_image_le
    have hc : finrank ℝ U ≤ finrank ℝ W + S.card := by
      have := Submodule.finrank_sup_add_finrank_inf_eq W T
      unfold U
      omega
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by exact_mod_cast hc) hρ.le) hcard
  intro x
  let z := ∑ i ∈ S, ⟪b i,x⟫_ℝ • w i
  have hz : z ∈ U := by
    apply Submodule.mem_sup_right
    exact Submodule.sum_mem _ fun i hi => T.smul_mem _
      (Submodule.subset_span (Finset.mem_image_of_mem w hi))
  rw [Submodule.starProjection_minimal]
  have hi : (⨅ y : U, ‖B x - (y : Y)‖) ≤ ‖B x - z‖ :=
    ciInf_le ⟨0,Set.forall_mem_range.mpr fun _ => norm_nonneg _⟩ (⟨z,hz⟩ : U)
  refine hi.trans ?_
  let z₀ := ∑ i ∈ S, ⟪b i,x⟫_ℝ • (m i • b i)
  have h₁ : ‖B x - z₀‖ ≤ ρ/2 * ‖x‖ := spectral_truncate b hb hm hn S hρ hsmall x
  have h₂ : ‖z₀ - z‖ ≤ ρ/2 * ‖x‖ := herr x
  linarith only [h₁,h₂,norm_sub_le_norm_sub_add_norm_sub (B x) z₀ z]

end DrumProof.Phase
