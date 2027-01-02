-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.WallSaving
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Barrier
open Real

set_option autoImplicit false

variable {c C X X' W bulk₁ bulk₂ : ℝ}

private theorem first_loss_bound {n m : ℕ} (u : Fin n → ℝ) (v : Fin m → ℝ)
    (hcomp : ∀ β : ℝ, β ≤ 1/2 → half v - β*first v ≤ half u - β*first u)
    (hc : 0 < c) (hC : 0 < C) (_hx : 0 ≤ X) (hx' : 0 ≤ X') (hw : 0 ≤ W)
    (h₁ : bulk₁-C*(X'+W) ≤ first u) (h₂ : half u ≤ bulk₂-c*X'+C*W)
    (h₃ : first v ≤ bulk₁-c*X) :
    half v ≤ bulk₂ - (fraction c C*c)*X + 2*C*W := by
  let β := fraction c C
  have hb : 0 < β := by unfold β fraction; positivity
  have hb' : β ≤ 1/4 := min_le_left _ _
  have hβ : β*C ≤ c := (le_div_iff₀ hC).mp (min_le_right _ _)
  have hm := hcomp β (by linarith only [hb'])
  change half v ≤ bulk₂ - (β*c)*X + 2*C*W
  linarith only [hm, h₂, mul_le_mul_of_nonneg_left h₃ hb.le,
    mul_le_mul_of_nonneg_left h₁ hb.le, mul_le_mul_of_nonneg_right hβ hx',
    mul_le_mul_of_nonneg_right (show β ≤ 1 by linarith only [hb']) (mul_nonneg hC.le hw)]

/-- A first-mean loss at the original ends transfers to the half-mean, even
when the free estimates use a different number of enlarged ends. -/
theorem half_of_first_loss {n : ℕ} (u v : Fin n → ℝ)
    (hn : ∀ i, 0 ≤ u i) (hv : ∀ i, u i ≤ v i)
    (hc : 0 < c) (hC : 0 < C) (hx : 0 ≤ X) (hx' : 0 ≤ X') (hw : 0 ≤ W)
    (h₁ : bulk₁-C*(X'+W) ≤ first u) (h₂ : half u ≤ bulk₂-c*X'+C*W)
    (h₃ : first v ≤ bulk₁-c*X) :
    half v ≤ bulk₂ - (fraction c C*c)*X + 2*C*W :=
  first_loss_bound u v (fun _ hb => compare_lists u v hn hv hb) hc hC hx hx' hw h₁ h₂ h₃

open Finset

/- For Hall's condition, take the largest selected value of v and count strictly
below the next value of u, using 1 as a sentinel. This includes all ties. -/
private theorem match_below_one {n m : ℕ} (u : Fin n → ℝ) (v : Fin m → ℝ)
    (hcount : ∀ t : ℝ, t ≤ 1 →
      (univ.filter fun j => v j < t).card ≤ (univ.filter fun i => u i < t).card) :
    ∃ f : {j // v j < 1} → Fin n, Function.Injective f ∧ ∀ j, u (f j) ≤ v j.val := by
  let A (j : {j // v j < 1}) := univ.filter fun i => u i ≤ v j.val
  have hHall : ∀ s : Finset {j // v j < 1}, s.card ≤ (s.biUnion A).card := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    obtain ⟨j, hj, hmax⟩ := s.exists_max_image (fun k => v k.val) hs
    let T := (insert 1 (univ.image u)).filter fun x => v j.val < x
    have h1 : (1 : ℝ) ∈ T := mem_filter.mpr ⟨mem_insert_self _ _, j.property⟩
    let t := T.min' ⟨1, h1⟩
    have ht : v j.val < t := (mem_filter.mp (T.min'_mem ⟨1, h1⟩)).2
    have ht1 : t ≤ 1 := T.min'_le 1 h1
    calc
      s.card ≤ (univ.filter fun k => v k < t).card := by
        refine card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
        exact fun k hk => mem_filter.mpr ⟨mem_univ _, (hmax k hk).trans_lt ht⟩
      _ ≤ (univ.filter fun i => u i < t).card := hcount t ht1
      _ ≤ (s.biUnion A).card := by
        apply card_le_card
        intro i hi
        refine mem_biUnion.mpr ⟨j, hj, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
        by_contra! hlt
        have hui : u i ∈ T := mem_filter.mpr
          ⟨mem_insert_of_mem (mem_image_of_mem u (mem_univ i)), hlt⟩
        exact (not_lt.mpr (T.min'_le _ hui)) (mem_filter.mp hi).2
  obtain ⟨f, hf, hmem⟩ := (all_card_le_biUnion_card_iff_existsInjective' A).mp hHall
  exact ⟨f, hf, fun j => (mem_filter.mp (hmem j)).2⟩

/-- Strict counts up to the cutoff suffice. Entries at or above the cutoff
may be present in either list in arbitrary numbers. -/
theorem compare_lists_of_counts {n m : ℕ} (u : Fin n → ℝ) (v : Fin m → ℝ)
    (hn : ∀ i, 0 ≤ u i)
    (hcount : ∀ t : ℝ, t ≤ 1 →
      (univ.filter fun j => v j < t).card ≤ (univ.filter fun i => u i < t).card)
    {β : ℝ} (hb : β ≤ 1/2) :
    half v - β*first v ≤ half u - β*first u := by
  obtain ⟨f, hf, hle⟩ := match_below_one u v hcount
  let g (x : ℝ) := √(mass x) - β*mass x
  have hz (x : ℝ) (h : 1 ≤ x) : g x = 0 := by
    simp [g, mass, max_eq_right (sub_nonpos.mpr h)]
  unfold half first
  rw [Finset.mul_sum, Finset.mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  change ∑ j, g (v j) ≤ ∑ i, g (u i)
  calc
    ∑ j, g (v j) = ∑ j ∈ univ.filter (fun j => v j < 1), g (v j) := by
      symm
      refine sum_subset (filter_subset _ _) ?_
      intro j hj h
      exact hz _ (le_of_not_gt fun hlt => h (mem_filter.mpr ⟨hj, hlt⟩))
    _ = ∑ j : {j // v j < 1}, g (v j.val) :=
      sum_subtype _ (by simp) (fun j => g (v j))
    _ ≤ ∑ i, g (u i) := by
      refine sum_le_sum_of_injOn f hf.injOn (subset_univ _) ?_ ?_
      · exact fun j _ => compare_mode hb (hn _) (hle j)
      · intro i _ _
        rw [← hz (max (u i) 1) (le_max_right _ _)]
        exact compare_mode hb (hn i) (le_max_left _ _)

/-- Counts through 1 suffice to transfer the loss, even if the second list
has more entries overall. -/
theorem half_of_first_loss_of_counts_le_one {n m : ℕ} (u : Fin n → ℝ) (v : Fin m → ℝ)
    (hn : ∀ i, 0 ≤ u i)
    (hcount : ∀ t : ℝ, t ≤ 1 →
      (univ.filter fun j => v j < t).card ≤ (univ.filter fun i => u i < t).card)
    (hc : 0 < c) (hC : 0 < C) (hx : 0 ≤ X) (hx' : 0 ≤ X') (hw : 0 ≤ W)
    (h₁ : bulk₁-C*(X'+W) ≤ first u) (h₂ : half u ≤ bulk₂-c*X'+C*W)
    (h₃ : first v ≤ bulk₁-c*X) :
    half v ≤ bulk₂ - (fraction c C*c)*X + 2*C*W :=
  first_loss_bound u v (fun _ hb => compare_lists_of_counts u v hn hcount hb)
    hc hC hx hx' hw h₁ h₂ h₃

/-- Transfer a first-mean loss using strict counting inequalities alone,
with independent list lengths. -/
theorem half_of_first_loss_of_counts {n m : ℕ} (u : Fin n → ℝ) (v : Fin m → ℝ)
    (hn : ∀ i, 0 ≤ u i)
    (hcount : ∀ t : ℝ,
      (univ.filter fun j => v j < t).card ≤ (univ.filter fun i => u i < t).card)
    (hc : 0 < c) (hC : 0 < C) (hx : 0 ≤ X) (hx' : 0 ≤ X') (hw : 0 ≤ W)
    (h₁ : bulk₁-C*(X'+W) ≤ first u) (h₂ : half u ≤ bulk₂-c*X'+C*W)
    (h₃ : first v ≤ bulk₁-c*X) :
    half v ≤ bulk₂ - (fraction c C*c)*X + 2*C*W :=
  half_of_first_loss_of_counts_le_one u v hn (fun t _ => hcount t)
    hc hC hx hx' hw h₁ h₂ h₃

end DrumProof.Barrier
