-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.WallRate
public import DrumProof.CoarseIntegral
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Module
open scoped ENNReal InnerProductSpace

set_option autoImplicit false

variable {m n : ℕ} {S K : Set (E m)} {ν : Measure (E m)} {t γ b : ℝ}

/-- On a positive trial space the control term is absorbed by the raw shift,
so the exceptional map is injective there. -/
theorem boundary_gain_raw_index {Z : Type} [AddCommGroup Z] [Module ℝ Z]
    [FiniteDimensional ℝ Z] (hS : MeasurableSet S) (hf : volume S ≠ ⊤)
    (ht : 0 < t) (hg : γ ≤ 1/4) (hb : 0 ≤ b)
    (D : sectionSpace hS →ₗ[ℝ] Z) (hd : finrank ℝ Z ≤ n)
    (hgain : ∀ v ∈ core hS, D v = 0 →
      wallForm γ b ν v ≤ ‖rawOperator hS v‖^2 + t/3 * wallControl b ν v ^ 2) :
    Projection.IndexLE (core hS) (wallForm γ b ν) (rawOperator hS) t n := by
  intro V _ hv hp
  have hi : Function.Injective (D.comp V.subtype) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hD
    by_contra hn
    have hpos := hp _ v.property (by simpa using hn)
    have hl := lt_of_le_of_lt
      (add_nonneg (sq_nonneg _) (mul_nonneg ht.le (raw_positive _))) hpos
    have hc := (wall_profile (hv v.property) (hg.trans (by norm_num)) hb ν).2.1 hl
    have hr : ⟪rawOperator hS v.val,v.val⟫_ℝ = multiplier f v.val.val :=
      compress_form (sectionSpace hS).subtypeₗᵢ v.val (section_integrable hS hf v.val)
    rw [← hr] at hc
    linarith only [hpos,hgain _ (hv v.property) hD,mul_le_mul_of_nonneg_left hc ht.le]
  exact (LinearMap.finrank_le_finrank_of_injective hi).trans hd

variable [NeZero m] [IsFiniteMeasure ν]

/-- The tube estimate pays for shifts below t. Above t the index costs at
most n per unit shift and vanishes from one onward. -/
theorem boundary_tail (hS : MeasurableSet S) (hf : volume S ≠ ⊤)
    (hK : MeasurableSet K) (hks : K ⊆ S) (htube : volume (tube K 1) ≠ ⊤)
    (ht : 0 < t) (ht' : t ≤ 1) (hg : γ ≤ 1/4) (hb : 1/4 ≤ b)
    (hν : volume.restrict (S \ K) ≤ ν)
    (hi : Projection.IndexLE (core hS) (wallForm γ b ν) (rawOperator hS) t n) :
    (∀ s : ℝ, 0 < s → ∃ d, Projection.IndexLE (core hS) (wallForm γ b ν) (rawOperator hS) s d) ∧
    IntegrableOn (fun s => (shifted (core hS) (wallForm γ b ν) (rawOperator hS) s : ℝ)) (Ioi 0) ∧
    (∫ s in Ioi (0:ℝ), (shifted (core hS) (wallForm γ b ν) (rawOperator hS) s : ℝ)) ≤
      tubeRate m t (vol (tube K 1)) (vol (S \ K)) + n := by
  obtain ⟨hfin,hd,hrate⟩ := wall_index hS hf hK hks htube ht ht' hg hb hν
  have he := exact_shifted hfin
  have hm := he.mono raw_positive
  have hmid (s : ℝ) (hs : t ≤ s) :
      shifted (core hS) (wallForm γ b ν) (rawOperator hS) s ≤ n :=
    (hm ht (ht.trans_le hs) hs).trans ((he t ht n).mp hi)
  have hlarge (s : ℝ) (hs : 1 ≤ s) :
      shifted (core hS) (wallForm γ b ν) (rawOperator hS) s = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply (he s (zero_lt_one.trans_le hs) 0).mp
    apply Projection.index_vanishes
    intro v hv
    have hl := (wall_profile hv (hg.trans (by norm_num)) (le_trans (by norm_num) hb) ν).1
    have hr : ⟪rawOperator hS v,v⟫_ℝ = multiplier f v.val :=
      compress_form (sectionSpace hS).subtypeₗᵢ v (section_integrable hS hf v)
    rw [← hr] at hl
    exact hl.trans (le_add_of_nonneg_of_le (sq_nonneg _)
      (le_mul_of_one_le_left (raw_positive v) hs))
  obtain ⟨hint,hbound⟩ := Barrier.integrate_shifts (r := 0) ht zero_lt_one hd hm
    (fun _ _ => le_rfl) hmid hlarge
  rw [Nat.cast_zero,mul_zero,add_zero,one_mul] at hbound
  exact ⟨hfin,hint,hbound.trans (add_le_add hrate le_rfl)⟩

end DrumProof.Grid.Frequency
