-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.RowFamily
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set

set_option autoImplicit false

variable {n : ℕ} {H : ℝ} {s : Finset (Row n)} {k : ℕ → ℤ} {N : ℕ}

/-- A consecutive range covering all row indices, with both ends beyond the cutoff. -/
theorem exists_rowRange (s : Finset (Row n)) (hH : 0 < H) (R : ℝ) :
    ∃ (k : ℕ → ℤ) (N : ℕ), Function.Injective k ∧
      (∀ i, k (i+1) = k i + 1) ∧ H * k 0 < -R ∧ R < H * k N ∧
      0 < N ∧ ∀ p ∈ s, ∃ i < N, p.1 0 = k i := by
  obtain ⟨b, hb⟩ := exists_nat_gt (R / H)
  let m := b + s.sup (fun p => (p.1 0).natAbs) + 1
  have hbm : b < m := by unfold m; omega
  have hR : R < H * m := (div_lt_iff₀' hH).mp (hb.trans (by exact_mod_cast hbm))
  refine ⟨fun i => (i : ℤ) - m, m + m, ?_, ?_, ?_, ?_, by omega, ?_⟩
  · intro i j hij
    dsimp only at hij
    omega
  · intro i
    dsimp only
    omega
  · simpa using neg_lt_neg hR
  · simpa using hR
  · intro p hp
    have hp' : (p.1 0).natAbs < m := by
      have := Finset.le_sup (f := fun q : Row n => (q.1 0).natAbs) hp
      unfold m
      omega
    refine ⟨(p.1 0 + m).toNat, by omega, ?_⟩
    dsimp only
    omega

/-- Group a sum by the first coordinate of each row. -/
theorem sum_slabRows (hk : Function.Injective k)
    (hcover : ∀ p ∈ s, ∃ i < N, p.1 0 = k i) (g : Row n → ℝ) :
    ∑ i ∈ Finset.range N, ∑ p ∈ slabRows s (k i), g p = ∑ p ∈ s, g p := by
  have hmem (p : Row n) (hp : p ∈ s) : p.1 0 ∈ (Finset.range N).image k := by
    obtain ⟨i, hi, he⟩ := hcover p hp
    exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, he.symm⟩
  calc
    _ = ∑ j ∈ (Finset.range N).image k, ∑ p ∈ slabRows s j, g p :=
      (Finset.sum_image hk.injOn).symm
    _ = _ := Finset.sum_fiberwise_of_maps_to (g := fun p : Row n => p.1 0) hmem g

theorem sum_slabRows_boxCost (H : ℝ) (hk : Function.Injective k)
    (hcover : ∀ p ∈ s, ∃ i < N, p.1 0 = k i) :
    ∑ i ∈ Finset.range N, H * boxCost H (slabRows s (k i)) = H^(n+1) * s.card := by
  have hcard : ∑ i ∈ Finset.range N, ((slabRows s (k i)).card : ℝ) = s.card := by
    simpa using sum_slabRows hk hcover (fun _ => 1)
  rw [pow_succ', mul_assoc]
  simp only [boxCost, ← Finset.mul_sum, hcard]

theorem slabBand_disjoint (hH : 0 < H) (hk : Function.Injective k) :
    ∀ i j, i ≠ j → Disjoint (slabBand H (k i)) (slabBand H (k j)) := by
  have hsep (a b : ℤ) (hab : a < b) : Disjoint (slabBand H a) (slabBand H b) := by
    have hle : (a : ℝ) + 1 ≤ b := by exact_mod_cast Int.add_one_le_of_lt hab
    exact Set.disjoint_left.mpr fun _ hx hy =>
      (not_lt_of_ge (mul_le_mul_of_nonneg_left hle hH.le)) (hy.1.trans hx.2)
  intro i j hij
  rcases lt_or_gt_of_ne (hk.ne hij) with h | h
  · exact hsep _ _ h
  · exact (hsep _ _ h).symm

end DrumProof.Grid.Frequency
