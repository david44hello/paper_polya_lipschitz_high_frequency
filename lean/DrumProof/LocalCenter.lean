-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.LocalWindow

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set Metric
open scoped InnerProductSpace

set_option autoImplicit false

namespace Local

/-- A point outside D supplies a model on a larger ball, or certifies that
the entire window misses S. In the latter case the face at -H suffices. -/
private theorem center_cases {m : ℕ} (hm : 1 ≤ m) {S D : Set (E m)} {H R ρ : ℝ}
    (hR : 0 < R) (hr : R ≤ H) (hp : 0 < ρ) {P : Flat.Model m}
    (h : ∀ y, Flat.Zone S (2*H) y → y ∉ D → P S (2*H) ρ y) (x : E m) :
    ball x R ⊆ D ∨ (∃ y, ball x H ⊆ ball y (2*H) ∧ P S (2*H) ρ y) ∨
      ∃ v : E m, ‖v‖ = 1 ∧ ∀ z ∈ ball x H, z ∉ S ∧ -H-ρ ≤ ⟪z-x,v⟫_ℝ := by
  by_cases hd : ball x R ⊆ D
  · exact Or.inl hd
  obtain ⟨y,hy,hyD⟩ := Set.not_subset.mp hd
  have hb : ball x H ⊆ ball y (2*H) := by
    apply ball_subset_ball'
    rw [two_mul]
    exact add_le_add le_rfl ((mem_ball_comm.mp hy).le.trans hr)
  by_cases hyS : Flat.Zone S (2*H) y
  · exact Or.inr (Or.inl ⟨y,hb,h y hyS hyD⟩)
  let v : E m := EuclideanSpace.single ⟨0,hm⟩ 1
  have hv : ‖v‖ = 1 := by simp [v]
  refine Or.inr (Or.inr ⟨v,hv,fun z hz => ⟨fun hs => hyS ⟨z,hs,mem_ball.mp (hb hz)⟩,?_⟩⟩)
  have ha : |⟪z-x,v⟫_ℝ| ≤ H := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [← dist_eq_norm,← mul_one H]
    exact mul_le_mul (mem_ball.mp hz).le hv.le (norm_nonneg _) (hR.le.trans hr)
  exact (sub_le_self _ hp.le).trans (abs_le.mp ha).1

/-- Translate the supporting face to coordinates centered at x. -/
theorem plane_center {m : ℕ} (hm : 1 ≤ m) {S D : Set (E m)} {H R ρ : ℝ}
    (hR : 0 < R) (hr : R ≤ H) (hp : 0 < ρ)
    (h : ∀ x, Flat.Zone S (2*H) x → x ∉ D → Flat.Plane S (2*H) ρ x) (x : E m) :
    ball x R ⊆ D ∨ Flat.Plane S H ρ x := by
  rcases center_cases hm hR hr hp h x with hd | ⟨y,hb,v,u,hv,hu⟩ | ⟨v,hv,he⟩
  · exact Or.inl hd
  · refine Or.inr ⟨v,⟪y-x,v⟫_ℝ + u,hv,?_⟩
    intro z hz
    rw [← sub_add_sub_cancel z y x,add_comm (z-y),inner_add_left]
    simpa only [add_sub_assoc,add_le_add_iff_left] using hu z (hb hz)
  exact Or.inr ⟨v,-H,hv,fun z hz => ⟨fun hs => ((he z hz).1 hs).elim,fun _ => (he z hz).2⟩⟩

/-- Translate both faces of the strip by the same normal displacement. -/
theorem strip_center {m : ℕ} (hm : 1 ≤ m) {S D : Set (E m)} {H R ρ : ℝ}
    (hR : 0 < R) (hr : R ≤ H) (hp : 0 < ρ)
    (h : ∀ x, Flat.Zone S (2*H) x → x ∉ D → Flat.Strip S (2*H) ρ x) (x : E m) :
    ball x R ⊆ D ∨ Flat.Strip S H ρ x := by
  rcases center_cases hm hR hr hp h x with hd | ⟨y,hb,v,l,u,hv,hl,hu⟩ | ⟨v,hv,he⟩
  · exact Or.inl hd
  · refine Or.inr ⟨v,⟪y-x,v⟫_ℝ + l,⟪y-x,v⟫_ℝ + u,hv,add_le_add le_rfl hl,?_⟩
    intro z hz
    rw [← sub_add_sub_cancel z y x,add_comm (z-y),inner_add_left]
    simpa only [mem_Icc,add_assoc,add_sub_assoc,add_le_add_iff_left] using hu z (hb hz)
  exact Or.inr ⟨v,-H,-H,hv,le_rfl,fun z hz =>
    ⟨fun hs => ((he z hz).1 hs).elim,fun _ => Or.inr (he z hz).2⟩⟩

end Local

end DrumProof.Grid.Frequency
