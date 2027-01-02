-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.ChannelChain
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Phase.Channel
open Module Real Set Filter
open scoped Topology InnerProductSpace

variable {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- The dimension estimate on a mesh with matching trace metrics and
zero end values. Different intervals can have different state spaces. -/
theorem finite_transfer {n : ℕ} (l r E : Fin n → V → ℝ) (c : Fin n → ℝ)
    (h : ∀ i, Passage (l i) (r i) (E i) (c i))
    (hl : ∀ i : Fin n, i.val = 0 → l i = 0) (hr : ∀ i : Fin n, i.val+1 = n → r i = 0)
    (hc : ∀ i j : Fin n, i.val+1 = j.val → r i = l j)
    (hs : ∀ v, v ≠ 0 → (∑ j, E j v) < 0) :
    π * finrank ℝ V ≤ ∑ i, c i := by
  let Q (j : ℕ) := if hj : j < n then l ⟨j,hj⟩ else 0
  let F (j : ℕ) := if hj : j < n then E ⟨j,hj⟩ else 0
  let B (j : ℕ) := if hj : j < n then c ⟨j,hj⟩ else 0
  have h₀ : Q 0 = 0 := by
    unfold Q
    split
    · exact hl _ rfl
    rfl
  have h₁ : Q n = 0 := by simp [Q]
  have hu (i : Fin n) : Q (i.val+1) = r i := by
    unfold Q
    split
    · exact (hc i _ rfl).symm
    exact (hr i (by omega)).symm
  have he (j) (hj : j < n) : Passage (Q j) (Q (j+1)) (F j) (B j) := by
    have hh : Q (j+1) = r ⟨j,hj⟩ := hu ⟨j,hj⟩
    rw [hh]
    simp only [Q,F,B,dite_eq_left hj]
    intro S C hs
    exact h ⟨j,hj⟩ hs
  have hh := Passage.chain Q F B he h₀
  rw [h₁,← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range] at hh
  have ht : AtTrace 0 (∑ j, E j) (∑ j, c j) := by
    simpa only [F,B,dite_eq_left (Fin.isLt _),Fin.eta] using hh
  exact ht.finish fun z hz => by rw [Finset.sum_apply]; exact hs z hz

end DrumProof.Phase.Channel
