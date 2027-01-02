-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.BallConditions
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real

open Metric
open scoped ENNReal symmDiff

set_option autoImplicit false

/-- A short translation can change membership only within unit distance of the frontier. -/
private theorem shift_symmDiff_subset_tube {m : ℕ} (K : Set (E m)) {q : E m}
    (hq : ‖q‖ < 1) : K ∆ shift K q ⊆ tube K 1 := by
  rw [shift_preimage,symmDiff_def]
  intro x hx
  have hx₀ : x ∈ ball x 1 := mem_ball_self zero_lt_one
  have hx₁ : x + -q ∈ ball x 1 := by
    rwa [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_neg]
  have hs : (ball x 1 ∩ K).Nonempty ∧ (ball x 1 ∩ Kᶜ).Nonempty := by
    rcases hx with ⟨h,h'⟩ | ⟨h,h'⟩
    · exact ⟨⟨x,hx₀,h⟩,⟨x + -q,hx₁,h'⟩⟩
    · exact ⟨⟨x + -q,hx₁,h⟩,⟨x,hx₀,h'⟩⟩
  obtain ⟨⟨y,hy,hyK⟩,⟨w,hw,hwK⟩⟩ := hs
  have hcover : ball x 1 ⊆ closure K ∪ closure Kᶜ := by
    rw [← closure_union,union_compl_self,closure_univ]
    exact subset_univ _
  obtain ⟨z,hz,hf⟩ := isPreconnected_closed_iff.mp (convex_ball x 1).isPreconnected
    _ _ isClosed_closure isClosed_closure hcover
    ⟨y,hy,subset_closure hyK⟩ ⟨w,hw,subset_closure hwK⟩
  rw [← frontier_eq_closure_inter_closure] at hf
  unfold tube
  exact mem_iUnion₂.mpr ⟨z,hf,mem_ball_comm.mp hz⟩

/-- Subdivide each coordinate translation into short steps on K, then pay for
the symmetric difference with S just once. -/
theorem tube_motion {m : ℕ} {K S : Set (E m)} {p : ℝ}
    (hs : volume S ≠ ⊤) (ho : IsOpen K) (hf : volume K ≠ ⊤)
    (ht : volume (tube K 1) ≠ ⊤) (hp : vol (tube K 1) ≤ p)
    (he : vol (S ∆ K) ≤ p) : Motion S (4*p) (2*(4*p)) := by
  intro t ht₀ j
  let e : E m := EuclideanSpace.single j 1
  let n := ⌈t⌉₊ + 1
  have hp₀ := (vol_nonneg _).trans hp
  have hn : t < (n : ℝ) := by
    unfold n
    push_cast
    exact (Nat.le_ceil t).trans_lt (lt_add_one _)
  have hn₀ := ht₀.trans_lt hn
  have hn' : (n : ℝ) ≤ t + 2 := by
    unfold n
    push_cast
    linarith only [Nat.ceil_lt_add_one ht₀]
  have hk : change K (t • e) ≤ (n : ℝ)*p := by
    rcases K.eq_empty_or_nonempty with h | h
    · rw [h]
      apply le_trans _ (mul_nonneg hn₀.le hp₀)
      simp [change,shift,vol]
    have hq : ‖(t/n) • e‖ < 1 := by
      have he₁ : ‖e‖ = 1 := by simp [e]
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg ht₀ hn₀.le),he₁,mul_one]
      exact (div_lt_one hn₀).mpr hn
    have hstep : change K ((t/n) • e) ≤ p :=
      (measureReal_mono (shift_symmDiff_subset_tube K hq) ht).trans hp
    have hb := change_nsmul (U := K) ⟨ho,h,hf⟩ ((t/n) • e) n
    rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,mul_div_cancel₀ _ hn₀.ne'] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left hstep hn₀.le)
  apply (change_transfer hs hf (t • e)).trans
  linarith only [hk,he,mul_le_mul_of_nonneg_right hn' hp₀,mul_nonneg ht₀ hp₀,hp₀]

end DrumProof.Grid.Frequency
