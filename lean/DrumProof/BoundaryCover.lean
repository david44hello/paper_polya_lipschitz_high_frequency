-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.TubeBuffer
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Metric
open scoped ENNReal

set_option autoImplicit false

/-- Translate a frontier cover back along a fixed direction to cover the whole set. -/
theorem boundary_cover_volume {m n : ℕ} (hm : 1 ≤ m) {D : Set (E m)} {r w : ℝ}
    (hw : 0 < w) (hr : w ≤ r) (hs : D ⊆ ball 0 r) (y : Fin n → E m)
    (hc : ∀ x ∈ frontier D, ∃ i, x ∈ closedBall (y i) (3*w)) :
    vol D ≤ 4 * (r / w) * n * (packVolume m * (8*w)^m) := by
  -- Steps strictly shorter than w let us use open balls at the first exit.
  let v : E m := EuclideanSpace.single ⟨0,by omega⟩ (2*w/3)
  have hv : ‖v‖ = 2*w/3 := by simp [v,Real.norm_eq_abs,abs_of_pos hw]
  let N := ⌈3*(r/w)⌉₊
  have hN : (N : ℝ) ≤ 4*(r/w) := by
    have hratio := (one_le_div hw).mpr hr
    have h := Nat.ceil_lt_add_one (show 0 ≤ 3*(r/w) by linarith)
    exact h.le.trans (by linarith)
  let c (p : Fin N × Fin n) := y p.2 - (p.1.val+1) • v
  let S := fun p => ball (c p) (8*w/2)
  have hcover : D ⊆ ⋃ p, S p := by
    intro x hx
    have hbound (j : ℕ) (hj : x + j • v ∈ D) : j < N := by
      have hd := (dist_triangle_right (x + j • v) x 0).trans_lt
        (add_lt_add (mem_ball.mp (hs hj)) (mem_ball.mp (hs hx)))
      rw [dist_eq_norm,add_sub_cancel_left,RCLike.norm_nsmul ℝ,nsmul_eq_mul,hv] at hd
      have hj' : (j : ℝ) < 3*(r/w) := by
        rw [← mul_div_assoc,lt_div_iff₀ hw]
        linarith only [hd]
      exact Nat.cast_lt.mp (hj'.trans_le (Nat.le_ceil _))
    obtain ⟨j,hin,hout⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists
      (p := fun j => x + j • v ∉ D) (by simpa using hx)
      ⟨N,fun h => (lt_irrefl N) (hbound N h)⟩
    have hj := not_not.mp hin
    have hd : dist (x + (j+1) • v) (x + j • v) < w := by
      rw [succ_nsmul,← add_assoc,dist_eq_norm,add_sub_cancel_left,hv]
      linarith
    obtain ⟨z,hz,hxz⟩ := mem_iUnion₂.mp (near_frontier hout hj hd)
    obtain ⟨i,hi⟩ := hc z hz
    refine mem_iUnion.mpr ⟨(⟨j,hbound j hj⟩,i),?_⟩
    change x ∈ ball (y i - (j+1) • v) (8*w/2)
    rw [mem_ball,dist_sub_eq_dist_add_right]
    exact (dist_triangle _ z _).trans_lt (by linarith only [mem_ball.mp hxz,mem_closedBall.mp hi])
  have hf : volume (⋃ p, S p) ≠ ⊤ :=
    ((measure_iUnion_fintype_le volume S).trans_lt
      (ENNReal.sum_lt_top.mpr fun _ _ => measure_ball_lt_top)).ne
  apply (measureReal_mono hcover hf).trans
  apply (measureReal_iUnion_fintype_le S).trans
  simp only [S,pack_volume hm _ (by positivity : 0 < 8*w),Finset.sum_const,
    Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN (Nat.cast_nonneg n))
    (mul_nonneg (pack_pos m).le (by positivity))

end DrumProof.Grid.Frequency
