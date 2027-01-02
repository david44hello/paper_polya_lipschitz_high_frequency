-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.RowCore
public import DrumProof.NearCell
public import DrumProof.JoinedCore
public import DrumProof.RowMotion
public import DrumProof.TubeBuffer
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

variable {n : ℕ}

/-- First lengthen the intervals in their own cells. -/
def lengthened (H η : ℝ) (s : Finset (Row n)) :=
  ⋃ p ∈ s, (firstFrame n).point ''
    (Ioo (sInf p.2 - 2*η) (sSup p.2 + 2*η) ×ˢ baseCube H p)

/-- Copy to every neighboring column and include common internal joins. -/
def copied (H η : ℝ) (s : Finset (Row n)) :=
  interior (closure (⋃ a : Offset n, shift (lengthened H η s) (motion H a)))

theorem copied_open (H η : ℝ) (s : Finset (Row n)) : IsOpen (copied H η s) :=
  isOpen_interior

end DrumProof.Grid.Frequency
