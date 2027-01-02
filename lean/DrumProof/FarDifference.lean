-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.WallFraction
public import DrumProof.WallIteration
public import DrumProof.BasisRational
public import DrumProof.RationalFree
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

open Barrier
variable {m : ℕ} {D K T : Set (E m)} {hD : MeasurableSet D} {σ : Measure (E m)}
    {δ M B p L τ : ℝ}

private theorem residual_sum (hT : MeasurableSet T)
    {ι : Type} [Fintype ι] (u v a b : FourierSpace m) (f g : ι → FourierSpace m)
    (he : a-b = ∑ i, (f i-g i)) :
    ‖residual hT (u-v)‖ ≤ ‖u-a‖ + ‖v-b‖ + ∑ i, ‖residual hT (f i-g i)‖ := by
  rw [show u-v = (u-a)-(v-b)+(a-b) by abel,he,map_add,map_sub (residual hT) (u-a),
    map_sum]
  refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) (norm_sum_le _ _))
  exact add_le_add (residual_norm _ _) (residual_norm _ _)

private theorem pay_fractions (hδ : 0 < δ) (hM : 0 < M)
    (hτ : 0 < τ) (hτ' : τ ≤ 1/2) (g : RationalData 1400000 τ δ M)
    (a : ℝ) (ha : 0 ≤ a) :
    (τ/4)^4*a + (τ/4)^4*a +
      ∑ i, τ*δ/(16*M) * (4*(‖g.c i‖/δ)*a) ≤ τ*a := by
  have hc : ∑ i, ‖g.c i‖ ≤ M := by
    have hd := g.extra.trans (pow_le_one₀ (by positivity) (by linarith))
    have hs : (∑ i, ‖g.c i‖) ≤ (∑ i, ‖g.c i‖)/δ :=
      (le_div_iff₀ hδ).mpr (mul_le_of_le_one_right (by positivity) hd)
    linarith only [hs,g.coeff,norm_nonneg g.b,show 0 ≤ ∑ i, ‖g.c i‖ by positivity]
  have he (i) : τ*δ/(16*M) * (4*(‖g.c i‖/δ)*a) = τ*a/(4*M)*‖g.c i‖ := by
    field_simp
    ring
  simp_rw [he,← Finset.mul_sum]
  have h₁ := (mul_le_mul_of_nonneg_left hc (show 0 ≤ τ*a/(4*M) by positivity)).trans_eq
    (show τ*a/(4*M)*M = τ*a/4 by field_simp)
  have h₂ := pow_le_of_le_one (show 0 ≤ τ/4 by positivity)
    (by linarith : τ/4 ≤ 1) (show (4:ℕ) ≠ 0 by decide)
  linarith only [h₁,mul_le_mul_of_nonneg_right h₂ ha, mul_nonneg hτ.le ha]

/-- Apply the local restriction to the differences of the two resolvents,
then sum all the rational terms. Constants cancel before restriction. -/
theorem far_difference {hK : MeasurableSet K} [IsFiniteMeasure σ]
    (h : FarEstimate hK p B L) (hp : 0 ≤ p) (hB : 0 ≤ B)
    (ho : IsOpen D) (hf : volume D ≠ ⊤) (w : WallSpectrum hD σ)
    (hi : Kᶜ ⊆ D) (hs : ∀ᵐ x ∂σ, x ∈ K) (hτ : 0 < τ) (hτ' : τ ≤ 1/2) :
    AfterConditions (1400000*B*p*rankCost (m+3) τ) fun x =>
      ‖residual (region_measurable hK L τ) (rootDifference w x)‖ ≤ τ*‖x‖ := by
  obtain ⟨ι,b,r,hr,he,hw⟩ := wall_spectrum_basis ho w
  let δ := simpleGap (levels τ)
  let M := simpleCost (levels τ)
  have hδ : 0 < δ := gap_pos _
  have hM : 0 < M := cost_pos _
  obtain ⟨g⟩ := levels_data hτ hτ'
  let hT := region_measurable hK L τ
  let ε := τ*δ/(16*M)
  let J := (sectionMetric hD).J
  have hz (i) : GoodPole δ (g.z i) := ⟨hδ,gap_small _,g.size i,g.sep i⟩
  choose k hk hF using fun i => h τ hτ hτ' _ (hz i)
  choose P Q hP hQ hA using fun i => wall_fraction hf w hi hs b hr he (hz i) (g.c i) hT
    (show 0 ≤ ε by unfold ε; positivity) (hF i)
  have hc (i) := (hA i).mono (hk i) (fun _ h => h)
  refine (AfterConditions.all hc).mono ?_ ?_
  · rw [Fintype.card_fin]
    have h₁ : (g.n:ℝ) ≤ 1400000 * rankCost 2 τ := by linarith only [g.count]
    apply (mul_le_mul_of_nonneg_right h₁
      (show 0 ≤ B*p*rankCost (m+1) τ by unfold rankCost; positivity)).trans_eq
    rw [show m+3 = 2+(m+1) by omega]
    unfold rankCost
    rw [pow_add]
    ring
  intro x hx
  let a := g.b.re • x + ∑ i, P i x
  let d := g.b.re • J x + ∑ i, Q i (J x)
  have hsub : J a - d = ∑ i, (J (P i x) - Q i (J x)) := by
    unfold a d
    rw [map_add,map_smul,map_sum,add_sub_add_left_eq_sub,Finset.sum_sub_distrib]
  have h₁ : ‖J (eigRoot w.e w.modes.v x)-J a‖ ≤ (τ/4)^4*‖x‖ := by
    rw [← map_sub,(sectionMetric hD).norm_ext]
    exact basis_rational b hr g _ (eigRoot_symm _ _) hw P hP x
  have h₂ : ‖(sectionMetric hD).free (J x)-d‖ ≤ (τ/4)^4*‖x‖ := by
    have h' := rational_free hD g (J x) (fun i => Q i (J x)) (fun i => hQ i _)
    rw [(sectionMetric hD).norm_ext] at h'
    exact h'
  refine (residual_sum hT _ _ (J a) d (fun i => J (P i x)) (fun i => Q i (J x)) hsub).trans ?_
  exact (add_le_add (add_le_add h₁ h₂) (Finset.sum_le_sum fun i _ => hx i)).trans
    (pay_fractions hδ hM hτ hτ' g _ (norm_nonneg x))

end DrumProof.Grid.Frequency
