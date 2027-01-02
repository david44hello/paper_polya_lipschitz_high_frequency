-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.RowsToCovers
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

variable {n : ℕ}

def clearCell (H : ℝ) (z : E n) : Prop := ∃ j : Index (n+1), z ∈ cube H j

def rowVoid (H : ℝ) (s : Finset (Row n)) : Set (E (n+1)) :=
  {v | ∃ x z, v = (firstFrame n).point (x,z) ∧ clearCell H z ∧ v ∉ baseRegion H s}

def joined (H : ℝ) (s : Finset (Row n)) := (closure (rowVoid H s))ᶜ

def rims (H : ℝ) (s : Finset (Row n)) (r : ℝ) : Set (E (n+1)) :=
  ⋃ p ∈ s, (firstFrame n).point ''
    ((ball (sInf p.2) r ∪ ball (sSup p.2) r) ×ˢ baseCube H p)

abbrev Offset (n : ℕ) := Fin n → Fin 3

def motion (H : ℝ) (a : Offset n) : E (n+1) :=
  ∑ i : Fin n, ((a i : ℝ) - 1) • (H • EuclideanSpace.single i.succ (1:ℝ))

def leftWalls (H : ℝ) (s : Finset (Row n)) := ∑ p ∈ s, leftFace H p

def clearPoints (H : ℝ) (n : ℕ) : Set (E (n+1)) :=
  {v | ∃ x z, v = (firstFrame n).point (x,z) ∧ clearCell H z}

theorem in_region {H : ℝ} {s : Finset (Row n)} {x : ℝ} {z : E n} :
    (firstFrame n).point (x,z) ∈ baseRegion H s ↔
      ∃ p ∈ s, x ∈ p.2 ∧ z ∈ baseCube H p := by
  constructor
  · intro h
    obtain ⟨p,hp,v,hv,he⟩ := mem_iUnion₂.mp h
    have hi : Function.Injective (firstFrame n).point := by
      intro a b he'
      obtain ⟨a,z⟩ := a
      obtain ⟨b,z'⟩ := b
      have h₁ := congrArg (fun u : E (n+1) => u 0) he'
      have h₂ (i : Fin n) := congrArg (fun u : E (n+1) => u i.succ) he'
      refine Prod.ext ((firstFrame_point_zero a z).symm.trans
        (h₁.trans (firstFrame_point_zero b z'))) ?_
      ext i
      exact (firstFrame_point_succ a z i).symm.trans ((h₂ i).trans (firstFrame_point_succ b z' i))
    rw [hi he] at hv
    exact ⟨p,hp,hv⟩
  rintro ⟨p,hp,hx,hz⟩
  exact mem_iUnion₂.mpr ⟨p,hp,_,⟨hx,hz⟩,rfl⟩

end DrumProof.Grid.Frequency
