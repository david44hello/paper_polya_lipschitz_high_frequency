-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.SlabChannels
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Phase.Channel
open Module Real Set Filter
open scoped Topology InnerProductSpace

variable {V : Type} [AddCommGroup V] [Module ℝ V]
  {L R U : ℝ → V → ℝ} {E F : V → ℝ} {c d : ℝ}

/-- A single common metric shift can be used for a finite family.
It may depend on the allowed total slack. -/
def LimitPassage (L R : ℝ → V → ℝ) (E : V → ℝ) (c : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ ρ in 𝓝[>] (0:ℝ), Passage (L ρ) (R ρ) E (c + δ)

namespace LimitPassage

theorem mono (h : LimitPassage L R E c) (hle : c ≤ d) : LimitPassage L R E d := by
  intro δ hd
  filter_upwards [h δ hd] with ρ hρ
  exact hρ.mono (add_le_add hle le_rfl)

theorem trans (h : LimitPassage L R E c) (h' : LimitPassage R U F d) :
    LimitPassage L U (E+F) (c+d) := by
  intro δ hd
  filter_upwards [h _ (half_pos hd),h' _ (half_pos hd)] with ρ h₁ h₂
  rw [show c+d+δ = (c+δ/2)+(d+δ/2) by ring]
  exact h₁.trans h₂

theorem sum {n : ℕ} (l r : Fin n → ℝ → V → ℝ) (e : Fin n → V → ℝ) (b : Fin n → ℝ)
    (h : ∀ i, LimitPassage (l i) (r i) (e i) (b i))
    (hl : ∀ i : Fin n, i.val = 0 → l i = L) (hr : ∀ i : Fin n, i.val+1 = n → r i = R)
    (hc : ∀ i j : Fin n, i.val+1 = j.val → r i = l j) (hz : n = 0 → L = R) :
    LimitPassage L R (∑ i, e i) (∑ i, b i) := by
  intro δ hd
  let η := δ / ((n:ℝ)+1)
  have hη : 0 < η := by unfold η; positivity
  have hs : (∑ i, (b i + η)) ≤ (∑ i, b i) + δ := by
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have he : η * ((n:ℝ)+1) = δ := div_mul_cancel₀ _ (by positivity)
    linarith only [he,hη]
  have ht : ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ i, Passage (l i ρ) (r i ρ) (e i) (b i + η) :=
    eventually_all.mpr fun i => h i η hη
  filter_upwards [ht] with ρ hρ
  intro S B hS
  exact Passage.mono (traverse (fun i => l i ρ) (fun i => r i ρ) e (fun i => b i + η) (L ρ) (R ρ)
    hρ (fun i hi => congrFun (hl i hi) ρ) (fun i hi => congrFun (hr i hi) ρ)
    (fun i j hij => congrFun (hc i j hij) ρ) (fun hn => congrFun (hz hn) ρ)) hs hS

theorem finish [FiniteDimensional ℝ V] (h : LimitPassage 0 0 E c)
    (he : ∀ v, v ≠ 0 → E v < 0) : π * finrank ℝ V ≤ c := by
  apply le_of_forall_pos_le_add
  intro δ hd
  obtain ⟨ρ,hρ⟩ := (h δ hd).exists
  have ht : AtTrace 0 (0+E) (0+(c+δ)) := hρ (start V)
  rw [zero_add,zero_add] at ht
  exact ht.finish he

end LimitPassage

end DrumProof.Phase.Channel
