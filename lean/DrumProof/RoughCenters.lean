-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.RoughAnchor
public import DrumProof.RoughList
public import DrumProof.TubeMotion
public import DrumProof.Translations
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency.Rough
open Set MeasureTheory Metric
open scoped ENNReal symmDiff

set_option autoImplicit false

/-- The shift argument of `TubeMotion` at any radius larger than the displacement. -/
private theorem shift_subset_tube {m : ℕ} {K : Set (E m)} (ho : IsOpen K)
    {r : ℝ} {q : E m} (hq : ‖q‖ < r) : K ∆ shift K q ⊆ tube K r := by
  rw [shift_preimage,symmDiff_def]
  intro x hx
  have hx₀ : x ∈ ball x r := mem_ball_self ((norm_nonneg q).trans_lt hq)
  have hx₁ : x + -q ∈ ball x r := by
    rwa [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_neg]
  by_contra h
  have hcl : closure K ∩ ball x r ⊆ K := by
    rintro y ⟨hy,hyx⟩
    by_contra hyK
    rw [tube,ho.frontier_eq] at h
    exact h (mem_iUnion₂.mpr ⟨y,⟨hy,hyK⟩,mem_ball_comm.mp hyx⟩)
  have hs (ha : (ball x r ∩ K).Nonempty) : ball x r ⊆ K :=
    (convex_ball x r).isPreconnected.subset_of_closure_inter_subset ho ha hcl
  rcases hx with ⟨hin,hout⟩ | ⟨hin,hout⟩
  · exact hout (hs ⟨x,hx₀,hin⟩ hx₁)
  · exact hout (hs ⟨x + -q,hx₁,hin⟩ hx₀)

/-- Move the separated frontier points to interior centers with exterior
balls nearby. Their count controls the translation error outside D. -/
theorem centers {m : ℕ} (hm : 1 ≤ m) {w : ℝ} (hw : 32 ≤ w) {K D F : Set (E m)}
    (ho : IsOpen K) (hf : volume K ≠ ⊤) (ht : volume (tube K 1) ≠ ⊤)
    (hd : volume D ≠ ⊤) (hF : volume F ≠ ⊤)
    (hp : ∀ y, ball y (2*w) ⊆ D ∨ Flat.Plane K (4*w) 1 y)
    {q : E m} (hq : ‖q‖ ≤ w) :
    ∃ (n : ℕ) (p : Fin n → E m), (Pairwise fun i j => 2*w ≤ dist (p i) (p j)) ∧
      (∀ i, ball (p i) (w/4) ⊆ K) ∧
      (∀ i, ∃ z : E m, ball z (w/8) ⊆ ball (p i) w \ K) ∧
      change F q ≤ (n : ℝ)*(packVolume m*(20*w)^m) + 2*vol (F ∆ K) + vol D := by
  obtain ⟨n,c,hc,hsep,hvol⟩ := list hm ht hd hw (fun y _ => hp y)
  choose p hdist hin hout using fun i => anchor ho hw (hc i).1 (hc i).2
  refine ⟨n,p,?_,hin,hout,?_⟩
  · intro i j hij
    linarith only [dist_triangle4_left (p i) (p j) (c i) (c j),hdist i,hdist j,hsep hij,hw]
  have hq' : ‖q‖ < 2*w := by linarith only [hq,hw]
  have hfin := (tube_volume hm ht ((norm_nonneg q).trans hq'.le)).1
  have hk : change K q ≤ vol (tube K (2*w)) :=
    measureReal_mono (shift_subset_tube ho hq') hfin
  linarith only [change_transfer hF hf q,hk,hvol]

end DrumProof.Grid.Frequency.Rough
