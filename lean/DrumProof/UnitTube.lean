-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.LayerCover
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real

open Metric
open scoped ENNReal
variable {m : ℕ} {K : Set (E m)} {R L τ p B : ℝ}

def tube (K : Set (E m)) (R : ℝ) := ⋃ x ∈ frontier K, ball x R

theorem tube_measurable (K : Set (E m)) (R : ℝ) : MeasurableSet (tube K R) :=
  (isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball).measurableSet

theorem tube_volume (hm : 1 ≤ m) (hf : volume (tube K 1) ≠ ⊤) (hr : 0 ≤ R) :
    volume (tube K R) ≠ ⊤ ∧ vol (tube K R) ≤ vol (tube K 1) * (2*(R+1))^m := by
  have hh : ∀ x ∈ frontier K, ball x ((1:ℝ)/2) ⊆ tube K 1 := fun x hx => by
    intro y hy
    unfold tube
    exact mem_iUnion₂.mpr ⟨x,hx,ball_subset_ball (by norm_num : (1:ℝ)/2 ≤ 1) hy⟩
  obtain ⟨k,c,hk,hc⟩ := pack_cover hm zero_lt_one hf hh
  let S := fun i => ball (c i) (R+1)
  have hs : tube K R ⊆ ⋃ i, S i := by
    intro x hx
    unfold tube at hx
    obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp hx
    obtain ⟨i,hi⟩ := hc y hy
    exact mem_iUnion.mpr ⟨i,mem_ball.mpr ((dist_triangle x y _).trans_lt
      (add_lt_add_of_lt_of_le (mem_ball.mp hxy) (mem_closedBall.mp hi)))⟩
  have he : volume (⋃ i, S i) ≠ ⊤ :=
    (measure_iUnion_fintype_le volume S).trans_lt
      (ENNReal.sum_lt_top.mpr fun _ _ => measure_ball_lt_top) |>.ne
  refine ⟨measure_ne_top_of_subset hs he,?_⟩
  apply (measureReal_mono hs he).trans
  apply (measureReal_iUnion_fintype_le S).trans
  have hg (i) : volume.real (S i) = packVolume m * (2*(R+1))^m := by
    have ha := pack_volume hm (c i) (by positivity : 0 < 2*(R+1))
    rwa [show (2*(R+1))/2 = R+1 by ring] at ha
  simp_rw [hg,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc]
  rw [one_pow,mul_one] at hk
  exact mul_le_mul_of_nonneg_right hk (by positivity)

def region (K : Set (E m)) (L τ : ℝ) := K ∪ tube K (L*(1+|log τ|))

theorem region_measurable (hK : MeasurableSet K) (L τ : ℝ) : MeasurableSet (region K L τ) :=
  hK.union (tube_measurable _ _)

theorem buffer {x : E m} (hx : x ∈ region K L τ \ K) :
    ball x ((1+|log τ|)/2) ⊆ tube K ((L+1)*(1+|log τ|)) := by
  have htu : x ∈ tube K (L*(1+|log τ|)) := Or.resolve_left hx.1 hx.2
  unfold tube at htu ⊢
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp htu
  intro z hz
  have h := dist_triangle z x y
  refine mem_iUnion₂.mpr ⟨y,hy,mem_ball.mpr ?_⟩
  linarith only [h,mem_ball.mp hz,mem_ball.mp hxy,abs_nonneg (log τ)]

end DrumProof.Grid.Frequency
