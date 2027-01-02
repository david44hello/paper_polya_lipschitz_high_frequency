-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.BallConditions
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real

open Metric
open scoped ENNReal

set_option autoImplicit false

/-- A unit ball reaching both sides of the frontier meets the frontier itself. -/
private theorem buffer_compl_tube {m : ℕ} {K : Set (E m)} {R r : ℝ}
    (hR : 1 ≤ R) (hr : r+1 ≤ R) :
    ∀ x ∈ (K ∪ tube K R)ᶜ, ball x 1 ⊆ (K ∪ tube K r)ᶜ := by
  intro x hx y hy
  have hxK : x ∈ Kᶜ := fun h => hx (Or.inl h)
  have hxt : x ∉ tube K R := fun h => hx (Or.inr h)
  unfold tube at hxt
  rintro (hyK | hyt)
  · have hcover : ball x 1 ⊆ closure K ∪ closure Kᶜ := by
      intro z _
      by_cases hz : z ∈ K
      · exact Or.inl (subset_closure hz)
      · exact Or.inr (subset_closure (show z ∈ Kᶜ from hz))
    obtain ⟨z,hz,hf⟩ := isPreconnected_closed_iff.mp (convex_ball x 1).isPreconnected
      _ _ isClosed_closure isClosed_closure hcover
      ⟨y,hy,subset_closure hyK⟩ ⟨x,mem_ball_self zero_lt_one,subset_closure hxK⟩
    rw [← frontier_eq_closure_inter_closure] at hf
    exact hxt (mem_iUnion₂.mpr ⟨z,hf,mem_ball.mpr
      ((dist_comm x z).trans_lt ((mem_ball.mp hz).trans_le hR))⟩)
  · unfold tube at hyt
    obtain ⟨z,hz,hyz⟩ := mem_iUnion₂.mp hyt
    apply hxt
    refine mem_iUnion₂.mpr ⟨z,hz,mem_ball.mpr ?_⟩
    linarith only [dist_triangle x y z,dist_comm x y,mem_ball.mp hy,mem_ball.mp hyz,hr]

theorem annulus_buffer {m N i : ℕ} {K : Set (E m)} (hi : i < N) :
    ∀ x ∈ annulus K N i, ball x 1 ⊆ annulus K N (i+1) := by
  rintro x ⟨hx,hout⟩ y hy
  refine ⟨?_,buffer_compl_tube (R := 2*(N:ℝ)-i) ?_ ?_ x hout hy⟩
  · unfold tube at hx ⊢
    obtain ⟨z,hz,hxz⟩ := mem_iUnion₂.mp hx
    refine mem_iUnion₂.mpr ⟨z,hz,mem_ball.mpr ?_⟩
    push_cast
    linarith only [dist_triangle y x z,mem_ball.mp hy,mem_ball.mp hxz]
  · have hle : (i:ℝ)+1 ≤ N := by exact_mod_cast hi
    linarith only [hle,Nat.cast_nonneg (α := ℝ) N]
  · push_cast
    linarith

theorem exterior_buffer {m N : ℕ} {K : Set (E m)} (hN : 1 ≤ N) :
    ∀ x ∈ (K ∪ tube K (2*N+2))ᶜ, ball x 1 ⊆ (K ∪ tube K (2*N))ᶜ := by
  have hle : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  exact buffer_compl_tube (by linarith only [hle]) (by linarith)

/-- The last enlarged band still fits in the tube used for the covering estimate. -/
theorem annulus_volume {m : ℕ} {K : Set (E m)} {h p : ℝ}
    (hm : 1 ≤ m) (hf : volume (tube K 1) ≠ ⊤)
    (hp : vol (tube K 1) ≤ p) (hh : 1 ≤ h) (i : Fin (steps h)) :
    volume (annulus K (steps h) (i.val+1)) ≠ ⊤ ∧
      vol (annulus K (steps h) (i.val+1)) ≤ (44002:ℝ)^m*p*h^m := by
  have hpos := zero_lt_one.trans_le hh
  have hn : (steps h : ℝ) ≤ 7001*h := by
    unfold steps
    linarith only [hh,Nat.ceil_lt_add_one (by positivity : 0 ≤ 7000*h)]
  have hi : (i.val:ℝ)+1 ≤ steps h := by exact_mod_cast i.isLt
  have hs : annulus K (steps h) (i.val+1) ⊆ tube K (22000*h) := by
    rintro x ⟨hx,_⟩
    unfold tube at hx ⊢
    obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp hx
    refine mem_iUnion₂.mpr ⟨y,hy,ball_subset_ball ?_ hxy⟩
    push_cast
    linarith only [hn,hi,hh]
  obtain ⟨hu,hv⟩ := tube_volume hm hf (show 0 ≤ 22000*h by positivity)
  refine ⟨measure_ne_top_of_subset hs hu,(measureReal_mono hs hu).trans (hv.trans ?_)⟩
  have ht : 2*(22000*h+1) ≤ 44002*h := by linarith only [hh]
  rw [mul_comm ((44002:ℝ)^m) p,mul_assoc p,← mul_pow]
  exact mul_le_mul hp (pow_le_pow_left₀ (by positivity) ht m)
    (by positivity) ((vol_nonneg _).trans hp)

/-- Cover the frontier by finitely many closed unit balls and enlarge them by the
outer radius of the annulus. -/
theorem annulus_bounded {m : ℕ} {K : Set (E m)} (hm : 1 ≤ m)
    (hf : volume (tube K 1) ≠ ⊤) (N i : ℕ) :
    Bornology.IsBounded (annulus K N i) := by
  have hs : ∀ x ∈ frontier K, ball x ((1:ℝ)/2) ⊆ tube K 1 := by
    intro x hx y hy
    unfold tube
    exact mem_iUnion₂.mpr ⟨x,hx,ball_subset_ball (by norm_num : (1:ℝ)/2 ≤ 1) hy⟩
  obtain ⟨k,c,_,hc⟩ := pack_cover hm zero_lt_one hf hs
  have hb : Bornology.IsBounded (⋃ j, ball (c j) (2*(N:ℝ)+2+i+1)) :=
    Bornology.isBounded_iUnion.mpr fun _ => isBounded_ball
  apply hb.subset
  rintro x ⟨hx,_⟩
  unfold tube at hx
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp hx
  obtain ⟨j,hj⟩ := hc y hy
  exact mem_iUnion.mpr ⟨j,mem_ball.mpr ((dist_triangle x y _).trans_lt
    (add_lt_add_of_lt_of_le (mem_ball.mp hxy) (mem_closedBall.mp hj)))⟩

end DrumProof.Grid.Frequency
