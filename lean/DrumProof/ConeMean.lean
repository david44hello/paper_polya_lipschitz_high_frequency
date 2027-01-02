-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.ConeModel
public import DrumProof.ConePart
public import DrumProof.ConeRealSum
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

def mean (s : Finset ℕ) (f : ℕ → E m → ℂ) (ξ : E m) :=
  (↑((s.card:ℝ)⁻¹):ℂ) * ∑ j ∈ s, f j ξ

theorem mean_decay (s : Finset ℕ) {f : ℕ → E m → ℂ}
    (h : ∀ i, Decays (f i)) : Decays (mean s f) := by
  unfold Decays at *
  have he : Tendsto (fun ξ => ∑ i ∈ s, f i ξ) (cocompact (E m)) (𝓝 0) := by
    simpa using tendsto_finsetSum s (fun i _ => h i)
  unfold mean
  simpa only [mul_zero] using he.const_mul (↑((s.card:ℝ)⁻¹):ℂ)

theorem mean_estimate (s : Finset ℕ) (hs : 0 < s.card) (g : ℕ → ℂ) (a : ℝ)
    (h : (∑ i ∈ s, ‖g i‖) ≤ a*s.card) :
    ‖(↑((s.card:ℝ)⁻¹) : ℂ)*(∑ i ∈ s, g i)‖ ≤ a := by
  have hp : 0 < (s.card : ℝ) := by exact_mod_cast hs
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),
    inv_mul_le_iff₀ hp,mul_comm]
  exact (norm_sum_le _ _).trans h

theorem mean_error {f : ℕ → E m → ℂ} (s : Finset ℕ) (hs : 0 < s.card) (ξ : E m)
    (h : (∑ i ∈ s, error (f i) ξ) ≤ a*s.card) :
    ‖lowBand ξ - mean s (fun j => upperPart (f j)) ξ - mean s f ξ‖ ≤ a := by
  have he : (↑((s.card:ℝ)⁻¹):ℂ)*(∑ _i ∈ s, lowBand ξ) = lowBand ξ := by
    rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc,Complex.ofReal_inv,Complex.ofReal_natCast,
      inv_mul_cancel₀ (by positivity),one_mul]
  have h₀ := mean_estimate s hs (fun i => lowBand ξ - upperPart (f i) ξ - f i ξ) a h
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,mul_sub,mul_sub,he] at h₀
  exact h₀

/-- Finite averaging is done before choosing a compactly supported real
kernel. The two signs use the very same average on the upper band. -/
theorem mean_target {f : ℕ → E m → ℂ} (h : ∀ i, Candidate v (f i))
    (hd : 0 < δ) (s : Finset ℕ) (hs : 0 < s.card)
    (he : ∀ ξ, (∑ j ∈ s, error (f j) ξ) ≤ δ/2*s.card) :
    ∃ (b : Target m δ) (L ρ : ℝ), 0 < L ∧ 0 < ρ ∧ b.Faces v L ρ := by
  let F := fun j => upperPart (f j)
  have hr : Realizable v (mean s f) :=
    (Realizable.sum s fun i => (h i).realize).smul (by positivity)
  obtain ⟨k,⟨hi,L,ρ,hL,hρ,hk⟩,ht,hp⟩ := hr _ (half_pos hd)
  have hN (ξ) : ‖mean s F ξ‖ ≤ 1 := by
    apply mean_estimate s hs (fun i => F i ξ)
    simpa using Finset.sum_le_sum (s := s) (fun j _ => (h j).part_norm ξ)
  have hdec := mean_decay s (f := F) (fun j => (h j).part_decay)
  have hsym : Local.Symbol (mean s F) := by
    apply Symbol.of_decay _ hdec
    · intro ξ
      rw [mean,mean,map_mul,Complex.conj_ofReal,map_sum]
      exact congrArg _ (Finset.sum_congr rfl (fun j _ => (h j).part_symbol.real ξ))
    exact continuous_const.mul (continuous_finsetSum s (fun i _ => (h i).part_symbol.continuous))
  have hz (ξ) (hξ : kin ξ ≤ 1) : mean s F ξ = 0 := by
    simp [mean,F,upperPart,not_lt.mpr hξ]
  have hj (ξ) : conj (mean s F ξ) = -mean s F ξ := by
    rw [mean,map_mul,Complex.conj_ofReal,map_sum,← mul_neg,← Finset.sum_neg_distrib]
    exact congrArg _ (Finset.sum_congr rfl (fun j _ => (h j).part_odd ξ))
  have hh (ξ) : ‖lowBand ξ - mean s F ξ - transfer k ξ‖ ≤ δ := by
    have h₀ : ‖lowBand ξ - mean s F ξ - mean s f ξ‖ ≤ δ/2 := mean_error s hs ξ (he ξ)
    refine (norm_sub_le_norm_sub_add_norm_sub _ (mean s f ξ) _).trans ?_
    rw [norm_sub_rev (mean s f ξ)]
    linarith only [h₀,hp ξ]
  exact ⟨⟨k,transfer k,mean s F,hi,transfer_symbol hi ht,ht,fun _ => rfl,
    hsym,hdec,hN,hz,hj,hh⟩,L,ρ,hL,hρ,hk⟩

end Cone

end DrumProof.Grid.Frequency
