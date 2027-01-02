-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.SlabEndpoint
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Phase.Channel
open Module Real Set Filter
open scoped Topology InnerProductSpace

variable {V : Type} [AddCommGroup V] [Module ℝ V]
    {L R : ℝ → V → ℝ} {E F : V → ℝ} {c : ℝ}

theorem LimitPassage.energy (h : LimitPassage L R E c)
    (he : ∀ v, E v ≤ F v) : LimitPassage L R F c := by
  intro δ hd
  filter_upwards [h δ hd] with ρ hρ
  intro S B hS Y _ _ _ A x hx
  exact (hρ hS Y A x hx).mono (fun v => add_le_add le_rfl (he v)) le_rfl

theorem LimitPassage.refl (L : ℝ → V → ℝ) : LimitPassage L L 0 0 := by
  intro δ hd
  filter_upwards with ρ
  intro S B hS Y _ _ _ A x hx
  rw [add_zero,zero_add]
  exact (hS Y A x hx).mono (fun _ => le_rfl) (le_add_of_nonneg_right hd.le)

/-- The additional conditions may be chosen after the energy and
the trace measures of the complete mesh are known. -/
theorem LimitPassage.finish_on [FiniteDimensional ℝ V] (h : LimitPassage 0 0 E c)
    {n : ℕ} (D : V →ₗ[ℝ] (Fin n → ℝ))
    (he : ∀ v, D v = 0 → v ≠ 0 → E v < 0) :
    π * finrank ℝ V ≤ c + π*n := by
  apply le_of_forall_pos_le_add
  intro δ hd
  obtain ⟨ρ,hρ⟩ := (h _ (half_pos hd)).exists
  have ht : AtTrace 0 (0+E) (0+(c+δ/2)) := hρ (start V)
  rw [zero_add,zero_add] at ht
  let A := auxiliaryMetric ℝ
  obtain ⟨m,Q,K,hk,hm,hQ⟩ := ht ℝ A 0 (fun _ => by simp) _ (half_pos hd)
  have hi : Function.Injective (D.prod Q) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    by_contra hn
    have hh := (hQ z (congrArg Prod.snd hz)).trans_lt (he z (congrArg Prod.fst hz) hn)
    simp at hh
  have hl : finrank ℝ V ≤ n+m := by
    simpa [finrank_prod,finrank_pi] using LinearMap.finrank_le_finrank_of_injective hi
  have hl' := Nat.cast_le (α := ℝ) |>.mpr hl
  rw [Nat.cast_add] at hl'
  linarith only [hm,A.phase_nonneg hk,mul_le_mul_of_nonneg_left hl' pi_pos.le]

end DrumProof.Phase.Channel
