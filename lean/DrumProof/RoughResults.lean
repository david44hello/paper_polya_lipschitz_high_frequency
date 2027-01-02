-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.RoughAxes
public import DrumProof.RoughDetect
public import DrumProof.RoughRegular
public import DrumProof.StretchResults
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

namespace Rough

variable {d : ℕ} {C : ℝ}

theorem fixed_packets (hd : 2 ≤ d) (hc : 0 < C) (h : TypicalAxes d FixedAxes C) :
    SeparatedPackets d FixedAxes :=
  packets hd (detect_fixed hd) hc h

theorem moving_packets (hd : 2 ≤ d) (hc : 0 < C) (h : TypicalAxes d MovingAxes C) :
    SeparatedPackets d MovingAxes :=
  packets hd (detect_moving hd) hc h

theorem main_from_slices (hd : 2 ≤ d) (hi : Slice.LineBound)
    (hc : 0 < C) (h : TypicalAxes d MovingAxes C) :
    UniformAxes d ∧ FiniteSaving d ∧ (LipschitzArea d → LipschitzSaving d) :=
  perimeter_of_moving hd hi (moving_packets hd hc h)

end Rough

end DrumProof.Grid.Frequency
