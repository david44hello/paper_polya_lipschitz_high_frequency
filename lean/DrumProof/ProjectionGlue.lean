-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.PacketCut
import Mathlib.Tactic

set_option autoImplicit false

@[expose] public noncomputable section
namespace DrumProof.Grid.Packets
open Module
open scoped InnerProductSpace

variable {H Y X Y' X' : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y'] [InnerProductSpace ℝ Y']
    [NormedAddCommGroup X'] [InnerProductSpace ℝ X']
    {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Match the unchanged packets by their labels in `s`. Packets outside `s`
contribute zero to the projection of `u` on each side of the cut. -/
theorem projection_glue (p : Packets H Y X) (q : Packets H Y' X')
    (e : OrthonormalBasis ι ℝ X) (f : OrthonormalBasis κ ℝ X')
    {J : Type} (c : ι → J) (d : κ → J) (hc : Function.Injective c)
    (hd : Function.Injective d) (s : Set J)
    (hl : ∀ j ∈ s, ∃ i, c i = j) (hr : ∀ j ∈ s, ∃ i, d i = j)
    (hfixed : ∀ i j, c i = d j → c i ∈ s → p.R (e i) = q.R (f j))
    (u : H) (h₁ : ∀ i, c i ∉ s → ⟪p.R (e i),u⟫_ℝ = 0)
    (h₂ : ∀ j, d j ∉ s → ⟪q.R (f j),u⟫_ℝ = 0) :
    p.ambientProjection u = q.ambientProjection u := by
  classical
  let keep {α : Type} [Fintype α] (r : α → J) := Finset.univ.filter fun i => r i ∈ s
  have mem_keep {α : Type} [Fintype α] (r : α → J) (i : α) :
      i ∈ keep r ↔ r i ∈ s := by simp [keep]
  let label {α : Type} [Fintype α] (r : α → J) (hinj : Function.Injective r)
      (hcov : ∀ j ∈ s, ∃ i, r i = j) : ↥(keep r) ≃ ↥s := by
    refine Equiv.ofBijective (fun i => ⟨r i, (mem_keep r i).mp i.property⟩) ⟨?_, ?_⟩
    · intro i j h
      exact Subtype.ext (hinj (congrArg Subtype.val h))
    · intro j
      obtain ⟨i, hi⟩ := hcov j j.property
      exact ⟨⟨i, (mem_keep r i).mpr (hi.symm ▸ j.property)⟩, Subtype.ext hi⟩
  let L := label c hc hl
  let R := label d hd hr
  refine p.switched q e f (keep c) (keep d) (L.trans R.symm) ?_ u ?_ ?_
  · intro i
    exact hfixed i (R.symm (L i)) (congrArg Subtype.val (R.apply_symm_apply (L i)).symm)
      ((mem_keep c i).mp i.property)
  · exact fun i hi => h₁ i (mt (mem_keep c i).mpr hi)
  · exact fun j hj => h₂ j (mt (mem_keep d j).mpr hj)

end DrumProof.Grid.Packets
