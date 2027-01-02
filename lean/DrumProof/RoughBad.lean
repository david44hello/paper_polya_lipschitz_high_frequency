-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.FlatGeometry
public import DrumProof.UnitTube
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set Metric
open scoped InnerProductSpace symmDiff

set_option autoImplicit false

namespace Rough

/-- A failed unit ball test at an anchor gives a ball of radius w/32 in the
symmetric difference or the exceptional set. -/
theorem bad {m : ℕ} {K A D : Set (E m)} (ho : IsOpen K) {w : ℝ} (hw : 32 ≤ w)
    {y : E m} (hin : ball y (w/4) ⊆ A)
    (hout : ∃ z : E m, ball z (w/8) ⊆ ball y w \ A)
    (hp : ball y (2*w) ⊆ D ∨ Flat.Plane K (4*w) 1 y)
    (hb : ¬ (ball y 1 ⊆ K ∧ ball y 1 ⊆ tube K (3*w))) :
    ∃ z : E m, ball z (w/32) ⊆ ball y w ∩ ((K ∆ A) ∪ D) := by
  rw [symmDiff_def]
  rcases hp with hD | ⟨v,u,hv,hplane⟩
  · refine ⟨y,?_⟩
    intro x hx
    exact ⟨ball_subset_ball (show w/32 ≤ w by linarith) hx,
      Or.inr (hD (ball_subset_ball (show w/32 ≤ 2*w by linarith) hx))⟩
  by_cases hk : ball y 1 ⊆ K
  · have ht : ¬ ball y 1 ⊆ tube K (3*w) := fun h => hb ⟨hk,h⟩
    obtain ⟨p,hp,hpt⟩ := Set.not_subset.mp ht
    have hfull : ball y w ⊆ K := by
      intro x hx
      by_contra hxK
      have hcover : ball y w ⊆ closure K ∪ Kᶜ := by
        intro a _
        exact (em (a ∈ K)).imp_left fun ha => subset_closure ha
      obtain ⟨z,hz,hf⟩ := isPreconnected_closed_iff.mp (convex_ball y w).isPreconnected
        _ _ isClosed_closure ho.isClosed_compl hcover
        ⟨y,mem_ball_self (by linarith),subset_closure (hk (mem_ball_self zero_lt_one))⟩
        ⟨x,hx,hxK⟩
      have hzK : z ∈ frontier K := by rw [ho.frontier_eq]; exact hf
      apply hpt
      refine mem_iUnion₂.mpr ⟨z,hzK,mem_ball.mpr ?_⟩
      linarith only [hw,mem_ball.mp hp,mem_ball.mp hz,dist_triangle_right p z y]
    obtain ⟨z,hz⟩ := hout
    refine ⟨z,?_⟩
    intro x hx
    have h := hz (ball_subset_ball (show w/32 ≤ w/8 by linarith) hx)
    exact ⟨h.1,Or.inl (Or.inl ⟨hfull h.1,h.2⟩)⟩
  obtain ⟨p,hp,hpK⟩ := Set.not_subset.mp hk
  have proj (a b : E m) : ⟪a-b,v⟫_ℝ ≤ dist a b := by
    simpa only [hv,mul_one,dist_eq_norm] using real_inner_le_norm (a-b) v
  have hu : u ≤ 2 := by
    have h := (hplane p (ball_subset_ball (show 1 ≤ 4*w by linarith) hp)).2 hpK
    linarith only [h,proj p y,mem_ball.mp hp]
  let z := y + (w/8) • v
  have hzy : z-y = (w/8) • v := add_sub_cancel_left _ _
  have hd : dist z y = w/8 := by
    rw [dist_eq_norm,hzy,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith),hv,mul_one]
  have hzv : ⟪z-y,v⟫_ℝ = w/8 := by
    rw [hzy,real_inner_smul_left,real_inner_self_eq_norm_sq,hv,one_pow,mul_one]
  refine ⟨z,?_⟩
  intro x hx
  have hxy : x ∈ ball y (w/4) := by
    apply mem_ball.mpr
    linarith only [hw,mem_ball.mp hx,hd,dist_triangle x z y]
  refine ⟨ball_subset_ball (show w/4 ≤ w by linarith) hxy,Or.inl (Or.inr ⟨hin hxy,?_⟩)⟩
  intro hxK
  have h := (hplane x (ball_subset_ball (show w/4 ≤ 4*w by linarith) hxy)).1 hxK
  have he := proj z x
  rw [← sub_sub_sub_cancel_right z x y,inner_sub_left,hzv,dist_comm z x] at he
  linarith only [hw,hu,h,he,mem_ball.mp hx]

end Rough

end DrumProof.Grid.Frequency
