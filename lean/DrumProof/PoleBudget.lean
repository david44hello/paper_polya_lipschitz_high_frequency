-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.PoleAssembly
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open MeasureTheory Set Real

variable {m : ℕ} {K T : Set (E m)} {p A B δ τ M : ℝ}

/-- One scale of the rational approximation. δ controls the pole gaps and
also the distance to the extra pole. M is an upper bound on the sum of the
absolute values of the coefficients after partial fractions. -/
structure RationalData (A τ δ M : ℝ) where
  n : ℕ
  b : ℂ
  c : Fin n → ℂ
  z : Fin n → ℂ
  count : (n:ℝ) + 1 ≤ A * rankCost 2 τ
  error : ∀ r, 0 ≤ r → ‖rational b c z r - (f r : ℂ)‖ ≤ (τ/4)^4
  size : ∀ i, ‖z i‖ ≤ 2
  sep : ∀ i, ∀ r : ℝ, 0 ≤ r → δ ≤ ‖(r:ℂ) - z i‖
  apart : ∀ i, δ ≤ ‖extraPole (τ/4) - z i‖
  extra : δ ≤ (τ/4)^4
  coeff : ‖b‖ + 2*((∑ i, ‖c i‖)/δ) ≤ M

/-- One-pole approximation outside T at one scale for input in K. The residue is
included inside the real part before the real projection is taken. -/
def PoleEstimate (hK : MeasurableSet K) (hT : MeasurableSet T) (p B τ δ M : ℝ) : Prop :=
  ∀ z : ℂ, ‖z‖ ≤ 2 → (∀ r : ℝ, 0 ≤ r → δ ≤ ‖(r:ℂ) - z‖) →
    ∀ c : ℂ, ∃ k : ℕ, k ≤ B*p*rankCost (m+1) τ ∧
      Response hK hT (fun r => c * pole z r) k (‖c‖ * (τ/(2*M)))

theorem pay_poles (hK : MeasurableSet K) (hT : MeasurableSet T) (hp : 0 ≤ p) (hb : 0 ≤ B)
    (ht : 0 < τ) (ht' : τ ≤ 1/2) (hd : 0 < δ) (hm : 0 < M)
    (g : RationalData A τ δ M) (h : PoleEstimate hK hT p B τ δ M) :
    farApprox hK hT τ ((A*B)*p*rankCost (m+3) τ) := by
  let a := τ/4
  let d := coefficients a g.c g.z
  let c := -g.b - ∑ i, d i
  obtain ⟨k₀,hk₀,h₀⟩ := h (extraPole a) (extra_size (by unfold a; positivity)
    (by unfold a; linarith)) (fun r _ => g.extra.trans (pole_gap a r)) c
  choose k hk hu using fun i => h (g.z i) (g.size i) (g.sep i) (d i)
  have hs i : extraPole a ≠ g.z i := sub_ne_zero.mp
    (norm_ne_zero_iff.mp (hd.trans_le (g.apart i)).ne')
  have hz (r : ℝ) (hr : 0 ≤ r) (i) : (r:ℂ) ≠ g.z i := sub_ne_zero.mp
    (norm_ne_zero_iff.mp (hd.trans_le (g.sep i r hr)).ne')
  refine exterior_of_poles hK hT ht ht' g.b g.c g.z hs hz g.error ?_ ?_ h₀ hu
  · have hn : ∑ i, (k i : ℝ) ≤ g.n * (B*p*rankCost (m+1) τ) := by
      simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => hk i
    have hh := mul_le_mul_of_nonneg_right g.count
      (show 0 ≤ B*p*rankCost (m+1) τ by unfold rankCost; positivity)
    rw [show m+3 = 2+(m+1) by omega,rankCost,pow_add]
    push_cast
    unfold rankCost at hn hk₀ hh
    linarith only [hh,hn,hk₀]
  have hc : ‖c‖ + (∑ i, ‖d i‖) ≤ M :=
    (expansion_bound g.c g.z hd g.apart).trans g.coeff
  have hh := mul_le_mul_of_nonneg_right hc (show 0 ≤ τ/(2*M) by positivity)
  have he : M * (τ/(2*M)) = τ/2 := by field_simp
  rw [he,add_mul,Finset.sum_mul] at hh
  exact hh

theorem uniform_exterior (hK : MeasurableSet K) (hp : 0 ≤ p) (hb : 0 ≤ B)
    (h : ∀ τ : ℝ, 0 < τ → τ ≤ 1/2 → ∃ δ M : ℝ, 0 < δ ∧ 0 < M ∧
      Nonempty (RationalData A τ δ M) ∧ PoleEstimate hK hK p B τ δ M) :
    ExteriorApprox hK (A*B) p := by
  intro τ ht ht'
  obtain ⟨δ,M,hd,hm,⟨g⟩,hu⟩ := h τ ht ht'
  obtain ⟨k,hk,L,hL⟩ := pay_poles hK hK hp hb ht ht' hd hm g hu
  refine ⟨k,hk,L,fun v hv => (hL v hv).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by linarith) (cap_nonneg _)

end DrumProof.Grid.Frequency
