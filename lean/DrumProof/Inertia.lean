-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.Pencil
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Phase
open Module
variable {X : Type} [AddCommGroup X] [Module ℝ X]
    {ι : Type} [Fintype ι] {K A : X → ℝ}

/-- Positive index of a real form, testing all linear subspaces of a finite space. -/
def positiveIndex [FiniteDimensional ℝ X] (F : X → ℝ) :=
  sSup {m : ℕ | ∃ V : Submodule ℝ X, finrank ℝ V = m ∧ ∀ v ∈ V, v ≠ 0 → 0 < F v}

theorem positiveIndex_ge [FiniteDimensional ℝ X] {F : X → ℝ} (V : Submodule ℝ X)
    (hv : ∀ v ∈ V, v ≠ 0 → 0 < F v) : finrank ℝ V ≤ positiveIndex F := by
  refine le_csSup ⟨finrank ℝ X,?_⟩ (show ∃ W : Submodule ℝ X, finrank ℝ W = finrank ℝ V ∧
    ∀ v ∈ W, v ≠ 0 → 0 < F v from ⟨V,rfl,hv⟩)
  rintro _ ⟨W,rfl,_⟩
  exact Submodule.finrank_le W

theorem positiveIndex_le [FiniteDimensional ℝ X] {F : X → ℝ} {n : ℕ}
    (h : ∀ V : Submodule ℝ X, (∀ v ∈ V, v ≠ 0 → 0 < F v) → finrank ℝ V ≤ n) :
    positiveIndex F ≤ n := by
  refine csSup_le ⟨_,⊥,rfl,by simp⟩ ?_
  rintro _ ⟨V,rfl,hV⟩
  exact h V hV

namespace Pencil
variable (p : Pencil K A ι)

theorem includeLow_injective (t : ℝ) : Function.Injective (p.includeLow t) := by
  intro x y he
  funext i
  have h := congrArg (fun v => p.coords v i.val) he
  simpa [coord_include,i.property] using h

/-- Strict inertia, including all multiplicities and excluding equality. -/
theorem below_index [FiniteDimensional ℝ X] (t : ℝ) :
    positiveIndex (fun v => t * A v - K v) = p.below t := by
  apply le_antisymm
  · apply positiveIndex_le
    intro V hV
    have inj : Function.Injective ((p.restrict t).comp V.subtype) := by
      apply (injective_iff_map_eq_zero _).mpr
      intro v hv
      by_contra hn
      have h := hV v.val v.property (by simpa using hn)
      exact (sub_pos.mp h).not_ge (p.high_energy t hv)
    simpa [below,Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective inj
  have hv : ∀ v ∈ LinearMap.range (p.includeLow t), v ≠ 0 → 0 < t * A v - K v := by
    rintro v ⟨x,rfl⟩ hv
    exact sub_pos.mpr (p.low_energy t (by rintro rfl; simp at hv))
  have h := positiveIndex_ge (F := fun v => t * A v - K v) _ hv
  rw [LinearMap.finrank_range_of_inj (p.includeLow_injective t),Module.finrank_pi] at h
  exact h

end Pencil
end DrumProof.Phase
