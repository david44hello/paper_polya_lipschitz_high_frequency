-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.WindowMass
public import DrumProof.WindowSymbol
public import DrumProof.SmoothSeparator
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology

variable {m : ℕ} {K S A B T : Set (E m)} {u : E m → ℝ} {C D : ℝ}
    {x y : RealSpace m} {z : ℂ}

def windowCost (m : ℕ) (C : ℝ) := (2 + 8 * (m:ℝ)) * C^2

def windowSource (u : E m → ℝ) (x : RealSpace m) (ξ : E m) : ℝ :=
  2 * ‖windowFT (lap u) x ξ‖^2 + 8 * ∑ i, ‖windowFT (pd i u) x ξ‖^2

theorem window_source_bound (hu : u ∈ testFunctions B)
    (ho : ∀ t ∈ A, ∀ᶠ y in 𝓝 t, u y = 1)
    (hl : ∀ t, |lap u t| ≤ C) (hp : ∀ i t, |pd i u t| ≤ C)
    (hS : MeasurableSet S) (hs : B \ A ⊆ S) (x : RealSpace m) :
    Integrable (windowSource u x) ∧
    (∫ ξ, windowSource u x ξ) ≤ windowCost m C * ‖mask hS x‖^2 := by
  have hz (t) (ht : t ∉ S) := window_flat hu ho t (mt (@hs t) ht)
  have hi := (window_mass (lap_test hu) x).1
  have hj i := (window_mass (partial_test hu i) x).1
  have hk := integrable_finsetSum Finset.univ (fun i _ => hj i)
  refine ⟨(hi.const_mul 2).add (hk.const_mul 8),?_⟩
  unfold windowSource
  rw [integral_add (hi.const_mul _) (hk.const_mul _),integral_const_mul,
    integral_const_mul, integral_finsetSum _ (fun i _ => hj i)]
  have h₁ := window_upper (lap_test hu) hl hS (fun t ht => (hz t ht).1) x
  have h₂ := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    window_upper (partial_test hu i) (hp i) hS (fun t ht => (hz t ht).2 i) x
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h₂
  unfold windowCost
  linarith only [h₁,h₂]

theorem window_pointwise (hu : u ∈ testFunctions Kᶜ)
    (he : Helmholtz K z (fourierEmbedding m x) (fourierEmbedding m y))
    (ξ : E m) (hg : D * (1 + kin ξ) ≤ ‖(kin ξ:ℂ) - z‖^2) :
    D * (‖windowFT u x ξ‖^2 + ‖windowFT u y ξ‖^2) ≤
      windowSource u x ξ + windowSource u y ξ := by
  have hr : 0 ≤ kin ξ := sq_nonneg _
  apply le_of_mul_le_mul_left _ (show 0 < 1 + kin ξ by positivity)
  rw [← mul_assoc,mul_comm (1 + kin ξ) D]
  apply (mul_le_mul_of_nonneg_right hg (add_nonneg (sq_nonneg _) (sq_nonneg _))).trans
  have hy : exteriorTest K (fourierEmbedding m y)
      ((1-z.re) • fourierEmbedding m y + (-z.im) • fourierEmbedding m x) := he.2.2.2
  rw [← coupled_norm,weak_plane hu he.2.2.1,weak_plane hu hy,mul_add (1+kin ξ)]
  exact add_le_add (source_sq ξ _ (fun i => windowFT (pd i u) x ξ))
    (source_sq ξ _ (fun i => windowFT (pd i u) y ξ))

/-- The same localized estimate works on a high-frequency tail or on the whole
frequency space. The constant D uses only the gap on the selected frequencies. -/
theorem window_estimate (hu : u ∈ testFunctions B) (hB : B ⊆ Kᶜ)
    (ho : ∀ t ∈ A, ∀ᶠ y in 𝓝 t, u y = 1)
    (hl : ∀ t, |lap u t| ≤ C) (hp : ∀ i t, |pd i u t| ≤ C)
    (hS : MeasurableSet S) (hs : B \ A ⊆ S)
    (he : Helmholtz K z (fourierEmbedding m x) (fourierEmbedding m y))
    (hT : MeasurableSet T) (hg : ∀ ξ ∈ T, D * (1 + kin ξ) ≤ ‖(kin ξ:ℂ) - z‖^2) :
    D * ((∫ ξ in T, ‖windowFT u x ξ‖^2) + (∫ ξ in T, ‖windowFT u y ξ‖^2)) ≤
      windowCost m C * (‖mask hS x‖^2 + ‖mask hS y‖^2) := by
  have hv : u ∈ testFunctions Kᶜ := ⟨hu.1,hu.2.1,hu.2.2.trans hB⟩
  obtain ⟨hi,hx⟩ := window_source_bound hu ho hl hp hS hs x
  obtain ⟨hj,hy⟩ := window_source_bound hu ho hl hp hS hs y
  rw [mul_add (windowCost m C)]
  apply le_trans _ (add_le_add hx hy)
  have ha := (window_mass hu x).1
  have hb := (window_mass hu y).1
  rw [← integral_add hi hj,← integral_add ha.integrableOn hb.integrableOn,
    ← integral_indicator hT,← integral_const_mul]
  apply integral_mono (((ha.add hb).indicator hT).const_mul D) (hi.add hj)
  intro ξ
  change D * T.indicator (fun s => ‖windowFT u x s‖^2 + ‖windowFT u y s‖^2) ξ ≤
    windowSource u x ξ + windowSource u y ξ
  by_cases ht : ξ ∈ T
  · rw [indicator_of_mem ht]
    exact window_pointwise hv he ξ (hg ξ ht)
  rw [indicator_of_notMem ht,mul_zero]
  unfold windowSource
  positivity

def Separators (m : ℕ) (C : ℝ) :=
  ∀ A B : Set (E m), Bornology.IsBounded A → (∀ x ∈ A, ball x 1 ⊆ B) →
    ∃ u : E m → ℝ, u ∈ testFunctions B ∧ (∀ x ∈ A, ∀ᶠ y in 𝓝 x, u y = 1) ∧
      (∀ x, |u x| ≤ 1) ∧ (∀ x, |lap u x| ≤ C) ∧ ∀ i x, |pd i u x| ≤ C

end DrumProof.Grid.Frequency
