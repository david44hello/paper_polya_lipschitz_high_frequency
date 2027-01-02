-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.CoarseIntegral
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid
open Module Projection Barrier MeasureTheory Set
open scoped InnerProductSpace

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {domain : Submodule ℝ Y} {L : Y → ℝ} {B A : Y →ₗ[ℝ] Y} {ε : ℝ}

/-- Compare the full list B with the good sublist A above the small shifts.
Keeping the factor 1 - 2ε on the good square lets the bound on L pay for
the difference, without any commutation assumption on the two metrics. -/
theorem boundary_drop_index {s : ℝ} {n : ℕ} (hB : B.IsSymmetric) (hA : A.IsSymmetric)
    (ha : ∀ v, 0 ≤ ⟪A v,v⟫_ℝ) (hc : ∀ v, ⟪A v,v⟫_ℝ ≤ ‖v‖^2)
    (hp : ∀ v, 0 ≤ ⟪(A-B) v,v⟫_ℝ)
    (hr : ∀ v, ⟪(A-B) v,v⟫_ℝ ≤ 2*ε*⟪A v,v⟫_ℝ)
    (hL : ∀ v ∈ domain, L v ≤ 2*⟪B v,v⟫_ℝ)
    (hε : 0 < ε) (hε' : ε ≤ 1/8) (hs : 12*ε ≤ s)
    (hi : IndexLE domain L A (s/2) n) : IndexLE domain L B s n := by
  intro V hf hV hpos
  apply hi V hf hV
  intro v hv hn
  have he : 0 < 2*ε := by positivity
  have ht : 0 ≤ 1-2*ε := by linarith only [hε']
  have hlow : (1-2*ε)*⟪A v,v⟫_ℝ ≤ ⟪B v,v⟫_ℝ := by
    have h := hr v
    rw [LinearMap.sub_apply,inner_sub_left] at h
    linarith only [h]
  have hb := (mul_nonneg ht (ha v)).trans hlow
  have hsq : (1-2*ε)*‖A v‖^2 ≤ ‖B v‖^2 + 2*ε*⟪B v,v⟫_ℝ := by
    have h := norm_control (hA.sub hB) hp he
      (fun x => (hr x).trans (mul_le_mul_of_nonneg_left (hc x) he.le)) v
    have hy := sq_nonneg ‖(1-2*ε) • A v - B v‖
    simp only [LinearMap.sub_apply,inner_sub_left,norm_sub_sq_real,real_inner_smul_left,
      norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at h hy
    apply le_of_mul_le_mul_left _ he
    linarith only [hy,mul_le_mul_of_nonneg_left h ht,mul_le_mul_of_nonneg_left hlow he.le]
  apply lt_of_mul_lt_mul_left _ ht
  linarith only [hsq,hpos v hv hn,mul_le_mul_of_nonneg_left (hL v (hV hv)) he.le,
    mul_le_mul_of_nonneg_left hlow (show 0 ≤ s by linarith only [hε,hs]),
    mul_le_mul_of_nonneg_right hs hb]

/-- Restoring the omitted centers costs at most 48ε per rank in twice the
shift integral. The potential and its domain are unchanged. -/
theorem boundary_drop_integral {N : ℕ} (hB : B.IsSymmetric) (hA : A.IsSymmetric)
    (hb : ∀ v, 0 ≤ ⟪B v,v⟫_ℝ) (ha : ∀ v, 0 ≤ ⟪A v,v⟫_ℝ)
    (hc : ∀ v, ⟪A v,v⟫_ℝ ≤ ‖v‖^2) (hp : ∀ v, 0 ≤ ⟪(A-B) v,v⟫_ℝ)
    (hr : ∀ v, ⟪(A-B) v,v⟫_ℝ ≤ 2*ε*⟪A v,v⟫_ℝ)
    (hL : ∀ v ∈ domain, L v ≤ 2*⟪B v,v⟫_ℝ) (hε : 0 < ε) (hε' : ε ≤ 1/8)
    [FiniteDimensional ℝ (LinearMap.range (B-A))]
    (hrank : finrank ℝ (LinearMap.range (B-A)) ≤ N)
    (hfinite : ∀ s : ℝ, 0 < s → ∃ n, IndexLE domain L A s n)
    (hd : IntegrableOn (fun s => (shifted domain L A s : ℝ)) (Ioi 0)) :
    (∀ s : ℝ, 0 < s → ∃ n, IndexLE domain L B s n) ∧
    IntegrableOn (fun s => (shifted domain L B s : ℝ)) (Ioi 0) ∧
    2 * (∫ s in Ioi (0:ℝ), (shifted domain L B s : ℝ)) ≤
      6 * (∫ s in Ioi (0:ℝ), (shifted domain L A s : ℝ)) + 48*ε*N := by
  have hgood := exact_shifted hfinite
  have hpert (s : ℝ) (hs : 0 < s) :=
    perturb_index (B := B) ((hgood s hs _).mpr le_rfl)
  have hfin : ∀ s : ℝ, 0 < s → ∃ n, IndexLE domain L B s n :=
    fun s hs => ⟨_,hpert s hs⟩
  have hfull := exact_shifted hfin
  have hsmall (s : ℝ) (hs : 0 < s) : shifted domain L B s ≤ shifted domain L A s + N :=
    ((hfull s hs _).mp (hpert s hs)).trans (Nat.add_le_add_left hrank _)
  have hlarge (s : ℝ) (hs : 2 ≤ s) : shifted domain L B s = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply (hfull s (zero_lt_two.trans_le hs) 0).mp
    apply index_vanishes
    intro v hv
    exact (hL v hv).trans (le_add_of_nonneg_of_le (sq_nonneg _)
      (mul_le_mul_of_nonneg_right hs (hb v)))
  have hu := (integrate_shifts (n := 0) zero_lt_two zero_lt_two
    (hd.mono_set Ioo_subset_Ioi_self) (hfull.mono hb) hsmall
    (fun s hs => (hlarge s hs).le) hlarge).1
  refine ⟨hfin,hu,?_⟩
  have hmid (s : ℝ) (hs : 12*ε ≤ s) (_ : s ≤ 2) :
      shifted domain L B s ≤ shifted domain L A (s/2) + 0 := by
    have ht : 0 < s := lt_of_lt_of_le (by positivity) hs
    exact (hfull s ht _).mp (boundary_drop_index hB hA ha hc hp hr hL hε hε' hs
      ((hgood (s/2) (half_pos ht) _).mpr le_rfl))
  have h := integrate_ranges (N := N) (k := 0) hε.le hd hu
    (fun s hs => (hsmall s hs).trans (Nat.add_le_add_left (by omega) _)) hmid hlarge
  simpa using h

end DrumProof.Grid
