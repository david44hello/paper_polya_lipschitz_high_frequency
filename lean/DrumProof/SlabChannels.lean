-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.ChannelCountBound
import Mathlib.Tactic

set_option autoImplicit false

@[expose] public noncomputable section
namespace DrumProof.Phase.Channel

variable {V : Type} [AddCommGroup V] [Module ℝ V]
    {L M R E F : V → ℝ} {c d : ℝ}

/-- Compose two passages with a common trace at the cut. -/
theorem Passage.trans (h₁ : Passage L M E c) (h₂ : Passage M R F d) :
    Passage L R (E + F) (c + d) := by
  intro S B hS
  rw [← add_assoc, ← add_assoc]
  exact h₂ (h₁ hS)

theorem Passage.mono (h : Passage L R E c) (hle : c ≤ d) : Passage L R E d := by
  intro S B hS Y _ _ _ A x hx
  exact (h hS Y A x hx).mono (fun _ => le_rfl) (add_le_add le_rfl hle)

/-- Traverse a finite sequence of matching passages, retaining both end traces. -/
theorem traverse {n : ℕ} (l r E : Fin n → V → ℝ) (c : Fin n → ℝ) (L R : V → ℝ)
    (h : ∀ i, Passage (l i) (r i) (E i) (c i))
    (hl : ∀ i : Fin n, i.val = 0 → l i = L)
    (hr : ∀ i : Fin n, i.val+1 = n → r i = R)
    (hc : ∀ i j : Fin n, i.val+1 = j.val → r i = l j)
    (hz : n = 0 → L = R) : Passage L R (∑ j, E j) (∑ j, c j) := by
  induction n generalizing L with
  | zero =>
    rw [hz rfl]
    intro S B hS
    simpa using hS
  | succ n ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    have h₀ : Passage L (r 0) (E 0) (c 0) := by
      rw [← hl 0 rfl]
      exact h 0
    intro S B hS
    refine h₀.trans (ih (fun i => l i.succ) (fun i => r i.succ)
      (fun i => E i.succ) (fun i => c i.succ) (r 0) (fun i => h i.succ) ?_ ?_ ?_ ?_) hS
    · intro i hi
      exact (hc 0 i.succ (by simp [hi])).symm
    · intro i hi
      exact hr i.succ (congrArg Nat.succ hi)
    · intro i j hij
      exact hc i.succ j.succ (congrArg Nat.succ hij)
    · intro hn
      exact hr 0 (by simp [hn])

end DrumProof.Phase.Channel
