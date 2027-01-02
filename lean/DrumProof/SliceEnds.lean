-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.BallConditions
public import DrumProof.PhysicalSlice
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Mask.PhysicalSlice
open Set

set_option autoImplicit false

variable {d : ℕ} {F : Set (E d)} {e : E d} {f : Frame e} {I : Index d → Set ℝ}
    {H α l s t p : ℝ} {V : Submodule ℝ (E d → ℝ)}

private theorem bounds_of_overlap {S : Set ℝ} {a b c g z : ℝ}
    (ha : a ∉ S) (hb : b ∉ S) (h : Ioo c g ⊆ S)
    (hz : z ∈ Ioo a b) (hz' : z ∈ Ioo c g) : a ≤ c ∧ g ≤ b :=
  ⟨le_of_not_gt fun hca => ha (h ⟨hca,hz.1.trans hz'.2⟩),
    le_of_not_gt fun hbg => hb (h ⟨hz'.1.trans hz.2,hbg⟩)⟩

/-- Overlapping activation intervals with both endpoints excluded coincide. -/
theorem common_ends (hi : Activation F f H α I) {j : Index d} {a b c g z : ℝ}
    (h1 : Ioo a b ⊆ I j) (h2 : Ioo c g ⊆ I j)
    (ha : a ∉ I j) (hb : b ∉ I j) (hc : c ∉ I j) (hg : g ∉ I j)
    (hz : z ∈ Ioo a b) (hz' : z ∈ Ioo c g) : a = c ∧ b = g := by
  -- The endpoint exclusions already imply maximality for any set I j.
  have _ := hi
  have h := bounds_of_overlap ha hb h2 hz hz'
  have h' := bounds_of_overlap hc hg h1 hz' hz
  exact ⟨h.1.antisymm h'.1,h'.2.antisymm h.2⟩

variable (w : PhysicalSlice F f I H α l s t p V) (hi : Activation F f H α I)

include hi

private theorem ends_outside (i : Fin w.k) :
    w.b.l i ∉ I (w.b.cell i) ∧ w.b.r i ∉ I (w.b.cell i) :=
  ⟨fun h => (w.b.left i).not_gt (hi.subset _ h),
    fun h => (w.b.right i).not_gt (hi.subset _ h)⟩

variable (ht : t ∈ Ioo l s) (hc : ∀ x ∈ Ioo l s, ∀ i, t ∈ I i ↔ x ∈ I i)

include ht hc

/-- Each sampled activation interval covers the full open mesh interval. -/
theorem spans (i : Fin w.k) : w.b.l i ≤ l ∧ s ≤ w.b.r i := by
  obtain ⟨hl,hr⟩ := ends_outside w hi i
  have hsub : Ioo l s ⊆ I (w.b.cell i) := fun x hx =>
    (hc x hx _).mp ((w.indices _).mpr ⟨i,rfl⟩)
  exact bounds_of_overlap hl hr hsub (w.endpoints i).1 ht

/-- At a cut, a sampled cell is absent exactly when its interval ends there. -/
theorem on_cut (i : Fin w.k) {z : ℝ} (hz : z = l ∨ z = s) :
    (z ∈ I (w.b.cell i) ↔ z ∈ Ioo (w.b.l i) (w.b.r i)) ∧
    (z ∉ I (w.b.cell i) → z = w.b.l i ∨ z = w.b.r i) := by
  obtain ⟨hl,hr⟩ := ends_outside w hi i
  obtain ⟨ha,hb⟩ := spans w hi ht hc i
  have hls := (ht.1.trans ht.2).le
  have hz' : z ∈ Icc (w.b.l i) (w.b.r i) := by
    rcases hz with rfl | rfl
    · exact ⟨ha,hls.trans hb⟩
    · exact ⟨ha.trans hls,hb⟩
  have hsub := (w.endpoints i).2.2
  refine ⟨⟨fun h => ?_,fun h => hsub h⟩,fun hn => ?_⟩
  · exact ⟨lt_of_le_of_ne hz'.1 (fun he => hl (he.symm ▸ h)),
      lt_of_le_of_ne hz'.2 (fun he => hr (he ▸ h))⟩
  · rcases hz'.1.eq_or_lt with he | h
    · exact .inl he.symm
    · exact .inr (hz'.2.eq_or_lt.resolve_right fun h' => hn (hsub ⟨h,h'⟩))

/-- Openness makes every cell present at a cut visible at the sample height. -/
theorem cut_present {z : ℝ} (hz : z = l ∨ z = s) {j : Index d} (hj : z ∈ I j) :
    ∃ i, w.b.cell i = j := by
  have hls := ht.1.trans ht.2
  have hcl : z ∈ closure (Ioo l s) := by
    rw [closure_Ioo hls.ne]
    rcases hz with rfl | rfl
    · exact ⟨le_rfl,hls.le⟩
    · exact ⟨hls.le,le_rfl⟩
  obtain ⟨x,hx,hx'⟩ := mem_closure_iff.mp hcl (I j) (hi j).1 hj
  exact (w.indices j).mp ((hc x hx' j).mpr hx)

end DrumProof.Grid.Mask.PhysicalSlice
