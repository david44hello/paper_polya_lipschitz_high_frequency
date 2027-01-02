-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.LocalPredict
public import DrumProof.LocalTranslate
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

namespace Local
open scoped symmDiff
variable {m : ℕ} {S D E₀ : Set (E m)} {x v : E m} {r R a t c w ρ : ℝ}


def Low (u : RealSpace m) : Prop :=
  ∀ᵐ ξ, 1 < kin ξ → fourierEmbedding m u ξ = 0

def along (v : E m) (i : ℕ) := ((i:ℝ)/4) • v

theorem shift_along (v : E m) (u : RealSpace m) (i : ℕ) :
    ∀ᵐ ξ, fourierEmbedding m (shiftBy (-along v i) u) ξ =
    ((Real.fourierChar ⟪(1/4:ℝ) • v,ξ⟫_ℝ : ℂ)^i) * fourierEmbedding m u ξ := by
  filter_upwards [shift_all (-along v i) u] with ξ h
  have he : ⟪along v i,ξ⟫_ℝ = i • ⟪(1/4:ℝ) • v,ξ⟫_ℝ := by
    rw [along,real_inner_smul_left,real_inner_smul_left,nsmul_eq_mul]
    ring
  rw [h,inner_neg_left,neg_neg,he,AddChar.map_nsmul_eq_pow,Circle.smul_def,
    smul_eq_mul,Circle.coe_pow]

def predict (s : Finset ℕ) (d : ℕ → ℝ) (v : E m) (u : RealSpace m) :=
  ∑ i ∈ s, d i • shiftBy (-along v i) u

theorem predict_ae (s : Finset ℕ) (d : ℕ → ℝ) (v : E m) (u : RealSpace m) :
    ∀ᵐ ξ, fourierEmbedding m (predict s d v u) ξ =
      (∑ i ∈ s, (d i : ℂ)*(Real.fourierChar ⟪(1/4:ℝ) • v,ξ⟫_ℝ : ℂ)^i) *
      fourierEmbedding m u ξ := by
  let w := fun i => fourierEmbedding m (shiftBy (-along v i) u)
  have h : ⇑(∑ i ∈ s, d i • w i) =ᵐ[volume] ∑ i ∈ s, d i • (⇑(w i)) :=
    (Lp.coeFn_finsetSum _ _).trans (eventuallyEq_sum fun i _ => Lp.coeFn_smul (d i) (w i))
  simp only [predict,map_sum,map_smul]
  filter_upwards [h,ae_all_iff.mpr (shift_along v u)] with ξ he hz
  rw [he,Finset.sum_apply,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Pi.smul_apply,show w i ξ = _ from hz i,Complex.real_smul,mul_assoc]

/-- A finite combination of outward samples approximates a low-band
function. The shift lengths can be required to exceed any fixed width. -/
theorem translation_polynomial (ha : 0 < a) (K : ℕ) :
    ∃ (s : Finset ℕ) (d : ℕ → ℝ), (∀ i ∈ s, K ≤ i) ∧
      ∀ v : E m, ‖v‖ = 1 → ∀ u : RealSpace m, Low u →
        ‖u - predict s d v u‖ ≤ a*‖u‖ := by
  obtain ⟨s,d,hs,hp⟩ := predictor ha K
  refine ⟨s,d,hs,?_⟩
  intro v hv u hu
  rw [← (fourierEmbedding m).norm_map (u - _),map_sub,
    ← (fourierEmbedding m).norm_map u,
    show a*‖fourierEmbedding m u‖ = ‖a • fourierEmbedding m u‖ by
      rw [norm_smul,Real.norm_of_nonneg ha.le]]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [hu,predict_ae s d v u,Lp.coeFn_smul a (fourierEmbedding m u),
    Lp.coeFn_sub (fourierEmbedding m u) (fourierEmbedding m (predict s d v u))]
    with ξ hz he ha' h
  rw [h,Pi.sub_apply,he,ha',Pi.smul_apply,norm_smul,Real.norm_of_nonneg ha.le]
  rcases le_or_gt (kin ξ) 1 with hξ|hξ
  · rw [← one_sub_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right (hp _ (by simp) (phase_step hv hξ)) (norm_nonneg _)
  simp [hz hξ]

end Local

end DrumProof.Grid.Frequency
