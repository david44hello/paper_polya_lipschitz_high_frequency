-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.StripDeficit
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

open Module Barrier

variable {n : ℕ} {s : Finset (Row n)} {H η l c C t : ℝ} {k : ℤ}

structure LineModes (H η : ℝ) (s : Finset (Row n)) (C t : ℝ) where
  modes : RowModes H η s C t
  q : ∀ i, AxialMode H s (modes.e i).val (modes.v i)
  localEnergy : (∑ i, stripSquare H (stripSize n C) s (q i).g) ≤ C*boxCost H s

/-- The two free Riesz bounds use the enlarged ends. The wall modes
and their local energy concern the original ends. The free spectral
list can be longer or shorter than the supplied list of wall modes. -/
structure RowLists (H η : ℝ) (s : Finset (Row n)) (c C t : ℝ) where
  line : LineModes H η s C t
  count : ℕ
  free : Fin count → ℝ
  newEnds : ℝ
  newPos : 0 ≤ newEnds
  nonneg : ∀ i, 0 ≤ free i
  compare : ∀ r : ℝ, r ≤ 1 →
    (Finset.univ.filter fun j => line.modes.v j < r).card ≤ (Finset.univ.filter fun i => free i < r).card
  freeLower : firstBulk (n+1) * vol (copied H η s) -
    C*(newEnds + (faceCost H s + rowsExtra H η s)) ≤ first free
  freeUpper : half free ≤ π*weyl (n+2)*vol (copied H η s) - c*newEnds +
    C*(faceCost H s + rowsExtra H η s)

def FreeAndWall (n : ℕ) : Prop :=
  ∃ c C t₀ H₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < t₀ ∧ 10 ≤ H₀ ∧
    ∀ t : ℝ, 0 < t → t < t₀ → t ≤ 1/250 →
    ∀ η : ℝ, 0 < η → η < 1 → ∀ H : ℝ, H₀ ≤ H →
    ∀ (k : ℤ) (s : Finset (Row n)), (∀ p ∈ s, p.1 0 = k) → separatedRows s →
    Nonempty (RowLists H η s c C t)

theorem RowLists.loss (h : RowLists H η s c C t) (hc : 0 < C)
    (hη : 0 < η) (hη' : η < 1) (hH : 10 ≤ H)
    (hs : separatedRows s) (hk : ∀ p ∈ s, p.1 0 = k) :
    Nonempty (RowLoss H η s (min c (stripGain n C)) C t) := by
  have hf := strip_deficit hη hη' hH hs hk hc h.line.modes h.line.q h.line.localEnergy
  have hp : 0 ≤ boxCost H s := by
    have hh : 0 < H := by linarith
    unfold boxCost
    positivity
  refine ⟨⟨h.line.modes,h.count,h.free,_,h.newEnds,h.newPos,h.nonneg,h.compare,
    h.freeLower,?_,?_⟩⟩
  · exact h.freeUpper.trans (add_le_add
      (sub_le_sub le_rfl (mul_le_mul_of_nonneg_right (min_le_left _ _) h.newPos)) le_rfl)
  exact hf.trans (sub_le_sub le_rfl (mul_le_mul_of_nonneg_right (min_le_right _ _) hp))

theorem losses_of_lists (h : FreeAndWall n) : RowLosses n := by
  obtain ⟨c,C,t₀,H₀,hc,hC,ht₀,hH₀,hs⟩ := h
  refine ⟨min c (stripGain n C),C,t₀,H₀,lt_min hc (stripGain_pos _ hC),hC,ht₀,hH₀,?_⟩
  intro t ht ht' ht'' η hη hη' H hH k s hk hrow
  obtain ⟨w⟩ := hs t ht ht' ht'' η hη hη' H hH k s hk hrow
  exact w.loss hC hη hη' (hH₀.trans hH) hrow hk

theorem directional_of_lists (h : FreeAndWall n) :
    Potential (n+2) ∧ Directional (n+2) :=
  directional_of_losses (losses_of_lists h)

end DrumProof.Grid.Frequency
