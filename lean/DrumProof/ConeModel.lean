-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.ConeSequence
public import DrumProof.ConeCompose
public import DrumProof.ConeBump
public import DrumProof.ConeOperator
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

namespace Cone
open scoped ComplexConjugate
variable {m : ℕ} {v y ξ : E m} {p q : E m → ℂ} {r a σ δ : ℝ}

open Local
variable {k : E m → ℝ}

theorem regular_pos (j : ℕ) : 0 < regular j := by unfold regular; positivity

theorem aperture_bounds (j : ℕ) (ξ : E m) :
    0 ≤ aperture j ξ ∧ aperture j ξ ≤ 1 :=
  ⟨le_min zero_le_one (mul_nonneg (by positivity) (le_max_right _ _)),min_le_left _ _⟩

theorem cone_data (hv : ‖v‖ = 1) (j : ℕ) :
    Approx v (cone v j) ∧ Continuous (cone v j) ∧
    (∀ ξ, cone v j (-ξ) = conj (cone v j ξ)) ∧
    (∀ ξ, ‖(beta ξ:ℂ) * cone v j ξ‖ ≤ 1) := by
  let p : E m → ℂ := fun ξ => aperture j ξ
  have hp : Continuous p := by unfold p aperture kin; fun_prop
  have h₁ (ξ) : ‖p ξ‖ ≤ 1 := by
    unfold p
    rw [Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (aperture_bounds j ξ).1]
    exact (aperture_bounds j ξ).2
  have h₂ : Approx v (fun ξ => p (side v ξ)) :=
    ⟨1+1,by norm_num,tangent_approx hv p hp h₁⟩
  have hs := regular_pos j
  refine ⟨h₂.mul (pair_approx hv hs),?_,?_,?_⟩
  · exact (hp.comp (show Continuous (side v) by unfold side; fun_prop)).mul
      (pair_continuous hs v)
  · intro ξ
    have he : side v (-ξ) = -side v ξ := by
      rw [side,side,inner_neg_right,neg_smul,neg_sub_neg,neg_sub]
    simp [cone,he,pair_real hs,aperture,kin]
  intro ξ
  rcases le_or_gt (kin (side v ξ)) 1 with hξ|hξ
  · rw [cone,mul_left_comm,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (h₁ _)).trans (pair_bound hv hs ξ hξ)
  simp [cone,aperture,max_eq_right (sub_nonpos.mpr hξ.le)]

theorem beta_neg (ξ : E m) : beta (-ξ) = beta ξ := by simp [beta,symbol,kin]

theorem transfer_symbol (hi : Integrable k) (ht : Decays (transfer k)) :
    Local.Symbol (transfer k) := by
  have h := kernel_symbol hi
  refine Symbol.of_decay ((Complex.continuous_ofReal.comp (beta_continuous m)).mul
    h.continuous) ht ?_
  intro ξ
  simp [transfer,beta_neg,h.real]

theorem decay_mul (h : Decays p) (hq : Approx v q) :
    Decays (fun ξ => p ξ*q ξ) := by
  obtain ⟨C,hC,hb⟩ := hq
  unfold Decays at *
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) ?_
    (show Tendsto (fun ξ => ‖p ξ‖ * C) (cocompact (E m)) (𝓝 0) by
      simpa using h.norm.mul_const C)
  intro ξ
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hb.bound ξ) (norm_nonneg _)

theorem model_data (hv : ‖v‖ = 1) (k : ℕ → E m → ℝ) (j : ℕ)
    (hi : Integrable (k j)) (hn : ∀ ξ, ‖𝓕 (toC (k j)) ξ‖ ≤ 1)
    (ht : Decays (transfer (k j))) :
    Local.Symbol (model v k j) ∧ Decays (model v k j) ∧
      (∀ ξ, ‖model v k j ξ‖ ≤ 1) ∧ (∀ ξ, kin ξ = 1 → model v k j ξ = 0) := by
  obtain ⟨ha,hc,hs,hb⟩ := cone_data hv j
  have h := transfer_symbol hi ht
  have hf := decay_mul ht ha
  refine ⟨Symbol.of_decay (h.continuous.mul hc) hf ?_,hf,?_,?_⟩
  · intro ξ
    simp only [model,h.real,hs,map_mul]
  · intro ξ
    unfold model transfer
    rw [mul_right_comm,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hn _)).trans (hb ξ)
  intro ξ hξ
  simp [model,transfer,beta,symbol,f,high,hξ]

end Cone

end DrumProof.Grid.Frequency
