-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.WallLine
public import DrumProof.FirstCube
public import DrumProof.FrameSwap
public import DrumProof.LongRowList
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

open Barrier Module
variable {n : ℕ}

abbrev Row (n : ℕ) := (Fin (n+1) → ℤ) × Set ℝ

def baseCube (H : ℝ) (p : Row n) : Set (E n) :=
  cube (d := n+1) H (fun i => p.1 i.succ)

def baseRegion (H : ℝ) (s : Finset (Row n)) : Set (E (n+1)) :=
  ⋃ p ∈ s, (firstFrame n).point '' (p.2 ×ˢ baseCube H p)

def faceCost (H : ℝ) (s : Finset (Row n)) :=
  ∑ i : Fin n, vol (baseRegion H s ∆
    shift (baseRegion H s) (H • EuclideanSpace.single i.succ 1))

def leftFace (H : ℝ) (p : Row n) : Measure (E (n+1)) :=
  Measure.map (fun z => (firstFrame n).point (sInf p.2,z)) (volume.restrict (baseCube H p))

def slabRows (s : Finset (Row n)) (k : ℤ) := s.filter (fun p => p.1 0 = k)

def separatedRows (s : Finset (Row n)) : Prop :=
  (∀ p ∈ s, p.2 = Ioo (sInf p.2) (sSup p.2) ∧ 1 ≤ sSup p.2 - sInf p.2) ∧
  (∀ p ∈ s, ∀ q ∈ s, p.1 = q.1 → p ≠ q → Disjoint p.2 q.2)

def slabBand (H : ℝ) (k : ℤ) := Ioo (H*k) (H*(k+1))

def boxCost (H : ℝ) (s : Finset (Row n)) := H^n * s.card

/-- Spectral and geometric input on finite unions of parallel rows.
The transverse dimension is n+1. The constants do not depend on the
number, lengths or relative positions of the rows. -/
def RowComparison (n : ℕ) : Prop :=
  ∃ a C t₀ H₀ : ℝ, 0 < a ∧ 0 < C ∧ 0 < t₀ ∧ 10 ≤ H₀ ∧
    ∀ t : ℝ, 0 < t → t < t₀ → t ≤ 1/250 →
    ∀ η : ℝ, 0 < η → η < 1 → ∀ H : ℝ, H₀ ≤ H →
    ∀ (k : ℤ) (s : Finset (Row n)), (∀ p ∈ s, p.1 0 = k) → separatedRows s →
    ∃ w : WallSection (n+1) t η,
      w.K =ᵐ[volume] baseRegion H s ∧ w.σ.real w.K = 0 ∧
      w.σ ≤ ∑ p ∈ s, leftFace H p ∧
      w.p ≤ C * (boxCost H s + faceCost H s) ∧
      w.c ≤ C * (η*boxCost H s + faceCost H s) ∧
      w.u ≤ π*weyl (n+2)*vol (baseRegion H s) - a*boxCost H s +
        C*(η*boxCost H s + faceCost H s)

end DrumProof.Grid.Frequency
