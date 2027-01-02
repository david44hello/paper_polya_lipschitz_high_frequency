-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.TrialSegment
public import DrumProof.TrialGlue
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory
open Phase.Channel

set_option autoImplicit false

variable {d : ℕ} {F Z : Set (E d)} {e : E d} {f : Frame e}
    {V : Submodule ℝ (E d → ℝ)} {hv : V ≤ testFunctions F}
    {γ b M J τ l s ℓ δ : ℝ} {L : Mask.Coordinates V} {r : ℝ → ℝ}

variable {T : FourierSpace (d-1) →ₗ[ℝ] FourierSpace (d-1)}

private theorem boundary_join {k : ℝ} (hi : IntegrableOn r (Ioc l s))
    (he : ‖e‖ = 1) (hz : BoxUnion Z) (hl : l ≤ k) (hs : k ≤ s)
    (h₁ : TrialSegment f hv T Z γ b M J L τ l k (∫ t in Ioc l k, r t))
    (h₂ : TrialSegment f hv T Z γ b M J L τ k s (∫ t in Ioc k s, r t)) :
    TrialSegment f hv T Z γ b M J L τ l s (∫ t in Ioc l s, r t) := by
  have hd : Disjoint (Ioc l k) (Ioc k s) :=
    disjoint_left.mpr fun _ hx hy => hy.1.not_ge hx.2
  rw [← Ioc_union_Ioc_eq_Ioc hl hs,setIntegral_union hd measurableSet_Ioc
    (hi.mono_set (Ioc_subset_Ioc_right hs)) (hi.mono_set (Ioc_subset_Ioc_left hl))]
  exact h₁.trans h₂ he hz hl hs

/-- Cut off cells of length ℓ until the last cell has length between ℓ and 2*ℓ. -/
theorem boundary_mesh (hℓ : 0 < ℓ) (hl : ℓ ≤ s-l) (hi : IntegrableOn r (Ioc l s))
    (he : ‖e‖ = 1) (hz : BoxUnion Z)
    (hstep : ∀ x y, l ≤ x → x < y → y ≤ s → ℓ ≤ y-x → y-x ≤ 2*ℓ →
      TrialSegment f hv T Z γ b M J L τ x y (∫ t in Ioc x y, r t)) :
    TrialSegment f hv T Z γ b M J L τ l s (∫ t in Ioc l s, r t) := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((s-l)/ℓ)
  suffices ∀ k : ℕ, ∀ x, l ≤ x → ℓ ≤ s-x → s-x ≤ k*ℓ →
      TrialSegment f hv T Z γ b M J L τ x s (∫ t in Ioc x s, r t) from
    this n l le_rfl hl ((div_lt_iff₀ hℓ).mp hn).le
  intro k
  induction k with
  | zero =>
    intro x _ hx h
    simp at h
    linarith only [hℓ,hx,h]
  | succ k ih =>
    intro x hx hlen h
    by_cases hu : s-x ≤ 2*ℓ
    · exact hstep x s hx (sub_pos.mp (hℓ.trans_le hlen)) le_rfl hlen hu
    have hxy : x < x+ℓ := lt_add_of_pos_right _ hℓ
    have hy : x+ℓ ≤ s := by linarith only [hlen]
    push_cast at h
    exact boundary_join (hi.mono_set (Ioc_subset_Ioc_left hx)) he hz hxy.le hy
      (hstep x _ hx hxy hy (by linarith) (by linarith))
      (ih _ (hx.trans hxy.le) (by linarith only [hu]) (by linarith only [h]))

/-- A uniform bound on sufficiently short cells gives the same integral price
on the full interval. -/
theorem boundary_fine_mesh (hδ : 0 < δ) (hl : l < s) (hi : IntegrableOn r (Ioc l s))
    (he : ‖e‖ = 1) (hz : BoxUnion Z)
    (hstep : ∀ x y, l ≤ x → x < y → y ≤ s → y-x < δ →
      TrialSegment f hv T Z γ b M J L τ x y (∫ t in Ioc x y, r t)) :
    TrialSegment f hv T Z γ b M J L τ l s (∫ t in Ioc l s, r t) := by
  refine small_cells hl hδ (fun x y => TrialSegment f hv T Z γ b M J L τ
    x y (∫ t in Ioc x y, r t)) hstep ?_
  intro x y z hx hxy hyz hzs
  exact boundary_join (hi.mono_set (Ioc_subset_Ioc hx hzs)) he hz hxy.le hyz.le

end DrumProof.Grid.Frequency
