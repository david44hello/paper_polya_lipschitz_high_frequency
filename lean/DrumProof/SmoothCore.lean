-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.SectionIndex
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Module
open scoped ENNReal

variable {m : ℕ} {D : Set (E m)} (hD : MeasurableSet D) (hf : volume D ≠ ⊤)

theorem full_portion_eq (x : core hD)
    {u : E m → ℝ} (hu : u ∈ testFunctions D) (he : u =ᵐ[volume] x.val.val) :
    portionMap hD hf MeasurableSet.univ x = u := by
  rw [portion_apply,← portion_congr he,portion,Set.indicator_univ]
  exact funext (reconstruct hu)

theorem full_portion_mem (x : core hD) :
    portionMap hD hf MeasurableSet.univ x ∈ testFunctions D ∧
    portionMap hD hf MeasurableSet.univ x =ᵐ[volume] x.val.val := by
  obtain ⟨u,hu,he⟩ := x.property
  rw [full_portion_eq hD hf x hu he]
  exact ⟨hu,he⟩

/-- Recover the unique smooth representative by full Fourier inversion.
This is a linear equivalence, including for the zero space. -/
def smoothCore : core hD ≃ₗ[ℝ] testFunctions D := by
  let P := (portionMap hD hf MeasurableSet.univ).codRestrict
    (testFunctions D) (fun x => (full_portion_mem hD hf x).1)
  apply LinearEquiv.ofBijective P
  constructor
  · intro x y he
    have h : portionMap hD hf MeasurableSet.univ x =
        portionMap hD hf MeasurableSet.univ y := congrArg Subtype.val he
    apply Subtype.ext
    apply Subtype.ext
    apply Lp.ext
    exact (full_portion_mem hD hf x).2.symm.trans
      (h.eventuallyEq.trans (full_portion_mem hD hf y).2)
  intro u
  obtain ⟨v,hv,he⟩ := section_test hD u.property
  exact ⟨⟨v,hv⟩,Subtype.ext (full_portion_eq hD hf ⟨v,hv⟩ u.property he)⟩

theorem smoothCore_rep (x : core hD) :
    (smoothCore hD hf x).val =ᵐ[volume] x.val.val :=
  (full_portion_mem hD hf x).2

theorem smoothCore_mass (x : core hD) :
    mass (smoothCore hD hf x).val = ‖x.val‖^2 :=
  (output_sq (u := x.val.val) (smoothCore_rep hD hf x).symm).symm

end DrumProof.Grid.Frequency
