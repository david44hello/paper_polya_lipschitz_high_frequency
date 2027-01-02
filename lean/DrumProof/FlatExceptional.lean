-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.FlatBudget
public import DrumProof.FlatNet
public import DrumProof.FlatCopies
public import DrumProof.FlatDifference
public import DrumProof.FlatPlane
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

namespace Flat
variable {m : ℕ} {S : Set (E m)} {x y v u : E m} {r a η H ρ L κ : ℝ}

/-- A pair of transverse supports bounds two coordinates. A grid of
translations in these two directions gives a uniform bound, including
in dimension one where no such pair can occur. -/
theorem exceptional (hm : 1 ≤ m) (hH : 0 < H) (he : 0 < η) (he' : η ≤ 1)
    (hk : 0 < κ) : ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, r₀ ≤ r →
      ∀ S : Set (E m), S ⊆ ball 0 r →
        ∃ D : Set (E m), IsOpen D ∧ D ⊆ ball 0 (2*r) ∧ vol D ≤ κ*r^(m-1) ∧
          ∀ x, Zone S H x → x ∉ D → ¬ Cross S H η x := by
  classical
  let a := η^2/32
  let L := 32*H/η^2+1
  have ha : 0 < a := by unfold a; positivity
  have ha' : 4*a ≤ η := by unfold a; nlinarith
  have hl : 0 < L := by unfold L; positivity
  obtain ⟨s,hs,hc⟩ := direction_net (m := m) ha
  obtain ⟨r₀,hr₀,hunion⟩ := union_budget hm s hl hk
  refine ⟨max H r₀,hH.trans_le (le_max_left _ _),?_⟩
  intro r hr S hS
  obtain ⟨hhr,hr'⟩ := max_le_iff.mp hr
  let D := fun v u => if η/2 ≤ dist v u ∧ η/2 ≤ dist v (-u) then
    cap S H a v ∩ cap S H a u else ∅
  have ho (v u) : IsOpen (D v u) := by
    unfold D
    split
    · exact (cap_open _ _ _ _).inter (cap_open _ _ _ _)
    exact isOpen_empty
  have hb (v u) : D v u ⊆ ball 0 (2*r) := by
    unfold D
    split
    · exact fun _ hx => zone_subset hS hhr hx.1.1
    exact empty_subset _
  refine ⟨⋃ v ∈ s, ⋃ u ∈ s, D v u,isOpen_iUnion fun v => isOpen_iUnion fun _ =>
    isOpen_iUnion fun u => isOpen_iUnion fun _ => ho v u,
    iUnion_subset fun v => iUnion_subset fun _ => iUnion_subset fun u =>
      iUnion_subset fun _ => hb v u,hunion r hr' D ?_,?_⟩
  · intro v hv u hu
    apply copies hm (hs v hv) (hs u hu) (hr₀.trans_le hr') hl (ho v u) (hb v u)
    unfold D
    split
    · rename_i hd
      intro x hx y hy s t hxy
      have hv' := cap_diff ha hx.1 hy.1
      have hu' := cap_diff ha hx.2 hy.2
      rw [hxy] at hv' hu'
      exact (plane_inverse (hs v hv) (hs u hu) he he' hd.1 hd.2 ha le_rfl hv' hu').trans_lt
        (lt_add_one _)
    simp
  intro x hz hn hcross
  obtain ⟨v,hv,u,hu,hd,hd',hx⟩ := pair_cover ha' hc hz hcross
  apply hn
  exact mem_iUnion₂.mpr ⟨v,hv,mem_iUnion₂.mpr ⟨u,hu,by
    unfold D
    rw [ite_eq_left ⟨hd,hd'⟩]
    exact hx⟩⟩

end Flat

end DrumProof.Grid.Frequency
