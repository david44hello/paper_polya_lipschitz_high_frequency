-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.RoughCore
public import DrumProof.RoughBound

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency.Rough
open Set Metric
open scoped InnerProductSpace

set_option autoImplicit false

/-- Recenter a frontier plane on each window outside D. A window meeting K
but missing its frontier lies entirely in K. -/
theorem clean {m : ℕ} (hm : 1 ≤ m) {K D : Set (E m)} (ho : IsOpen K)
    {H ρ : ℝ} (hH : 0 < H) (hρ : 0 < ρ)
    (h : ∀ x ∈ frontier K, ball x H ⊆ D ∨ Flat.Plane K (2*H) ρ x) :
    Good K D H ρ := by
  rintro y ⟨p,hp,hpy⟩ hy
  by_cases hf : (ball y H ∩ frontier K).Nonempty
  · obtain ⟨x,hxy,hx⟩ := hf
    rcases h x hx with hd | ⟨v,u,hv,hu⟩
    · exact (hy (hd (mem_ball_comm.mp hxy))).elim
    have hb : ball y H ⊆ ball x (2*H) := by
      apply ball_subset_ball'
      rw [two_mul]
      exact add_le_add le_rfl (mem_ball_comm.mp hxy).le
    refine ⟨v,⟪x-y,v⟫_ℝ + u,hv,?_⟩
    intro z hz
    rw [← sub_add_sub_cancel z x y,add_comm (z-x),inner_add_left]
    simpa only [add_sub_assoc,add_le_add_iff_left] using hu z (hb hz)
  have hin : ball y H ⊆ K := by
    apply (convex_ball y H).isPreconnected.subset_of_closure_inter_subset ho
      ⟨p,mem_ball.mpr hpy,hp⟩
    rintro x ⟨hx,hxy⟩
    by_contra hxK
    rw [ho.frontier_eq] at hf
    exact hf ⟨x,hxy,hx,hxK⟩
  let v : E m := EuclideanSpace.single ⟨0,hm⟩ 1
  have hv : ‖v‖ = 1 := by simp [v]
  refine ⟨v,H+ρ,hv,fun z hz => ⟨fun _ => ?_,fun hn => (hn (hin hz)).elim⟩⟩
  refine (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans ?_)
  apply le_trans _ (le_add_of_nonneg_right hρ.le)
  rw [← dist_eq_norm,← mul_one H]
  exact mul_le_mul (mem_ball.mp hz).le hv.le (norm_nonneg _) hH.le

end DrumProof.Grid.Frequency.Rough
