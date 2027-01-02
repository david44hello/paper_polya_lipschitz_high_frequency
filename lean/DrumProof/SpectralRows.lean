-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.EigenInputs
public import DrumProof.RowStripVolume
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

open Barrier Module
variable {n : ℕ} {H η t : ℝ} {k : ℤ} {s : Finset (Row n)}

abbrev RowModes (H η : ℝ) (s : Finset (Row n)) (C t : ℝ) :=
  LowModes (copied_open H η s).measurableSet (joined_open (H := H) (s := s)).measurableSet
    (leftWalls H s) (n+1+3) (C*rowsSize H s) C t

/-- Spectral comparison at one row family. The free and wall lists
can have different lengths, and only strict counts through one enter. -/
structure RowLoss (H η : ℝ) (s : Finset (Row n)) (c C t : ℝ) where
  modes : RowModes H η s C t
  count : ℕ
  free : Fin count → ℝ
  firstBulk : ℝ
  newEnds : ℝ
  newPos : 0 ≤ newEnds
  nonneg : ∀ i, 0 ≤ free i
  compare : ∀ r : ℝ, r ≤ 1 →
    (Finset.univ.filter fun j => modes.v j < r).card ≤ (Finset.univ.filter fun i => free i < r).card
  freeLower : firstBulk - C*(newEnds + (faceCost H s + rowsExtra H η s)) ≤ first free
  freeUpper : half free ≤ π*weyl (n+2)*vol (copied H η s) - c*newEnds +
    C*(faceCost H s + rowsExtra H η s)
  firstLoss : first modes.v ≤ firstBulk - c*boxCost H s

theorem RowLoss.data {c C : ℝ} (w : RowLoss H η s c C t)
    (hc : 0 < c) (hC : 0 < C)
    (hH : 10 ≤ H) (hη : 0 < η) (hη' : η < 1) (hs : separatedRows s) :
    Nonempty (WallData (copied_open H η s).measurableSet
      (joined_open (H := H) (s := s)).measurableSet (leftWalls H s)
      (rowsTrace H η (fraction c C*c) (2*C) s) (2*C*rowsSize H s) (2*C*rowsExtra H η s) t) := by
  have hh : 0 < H := by linarith
  have hx : 0 ≤ boxCost H s := by unfold boxCost; positivity
  have hw : 0 ≤ faceCost H s := Finset.sum_nonneg fun _ _ => vol_nonneg _
  have hz : 0 ≤ rowsExtra H η s := vol_nonneg _
  have hp : 0 ≤ rowsSize H s := add_nonneg hx hw
  have h := half_of_first_loss_of_counts_le_one w.free w.modes.v w.nonneg w.compare
    hc hC hx w.newPos (add_nonneg hw hz) w.freeLower w.freeUpper w.firstLoss
  obtain ⟨a⟩ := low_wall _ _ (copy_volumes hH hη hη' hs).1 (mul_nonneg hC.le hp) w.modes h
  exact a.weaken le_rfl (by rw [mul_assoc]) (by
    change C*rowsExtra H η s ≤ _
    linarith only [mul_nonneg hC.le hz])

def RowLosses (n : ℕ) : Prop :=
  ∃ c C t₀ H₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < t₀ ∧ 10 ≤ H₀ ∧
    ∀ t : ℝ, 0 < t → t < t₀ → t ≤ 1/250 →
    ∀ η : ℝ, 0 < η → η < 1 → ∀ H : ℝ, H₀ ≤ H →
    ∀ (k : ℤ) (s : Finset (Row n)), (∀ p ∈ s, p.1 0 = k) → separatedRows s →
    Nonempty (RowLoss H η s c C t)

theorem spectrum_of_losses (h : RowLosses n) : RowSpectrum n := by
  obtain ⟨c,C,t₀,H₀,hc,hC,ht₀,hH₀,h⟩ := h
  refine ⟨fraction c C*c,2*C,t₀,H₀,by unfold fraction; positivity,by positivity,ht₀,hH₀,?_⟩
  intro t ht ht' ht'' η hη hη' H hH k s hk hs
  obtain ⟨w⟩ := h t ht ht' ht'' η hη hη' H hH k s hk hs
  exact w.data hc hC (hH₀.trans hH) hη hη' hs

theorem directional_of_losses (h : RowLosses n) : Potential (n+2) ∧ Directional (n+2) :=
  directional_of_spectrum (spectrum_of_losses h)

end DrumProof.Grid.Frequency
