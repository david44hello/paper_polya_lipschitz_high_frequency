-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.GeomUniform
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

namespace Geom
open Rough
open scoped symmDiff
variable {m d : ℕ} {U : Set (E d)} {e : E d} {f : Frame e} {C R a k L : ℝ}

/-- Theorem B8.1 with the line counting bound and BV inputs on sections. -/
theorem fixed_axis (hd : 2 ≤ d) (hi : Slice.LineBound) (hc : 0 < C)
    (hs : SectionFacts d C) : AxisSaving d :=
  theorem_B8_1 hd (proved_axis_geometry (by omega)) (directional_from_intervals hd hi).2
    (fixed hd hc hs)

/-- The uniform-axis estimate of B8.4, Theorem A4.1 and Theorem 10.1.
The last assertion also takes the Lipschitz area formula. -/
theorem perimeter_results (hd : 2 ≤ d) (hi : Slice.LineBound)
    (hc : 0 < C) (hs : SurfaceFacts d C) :
    UniformAxes d ∧ FiniteSaving d ∧ (LipschitzArea d → LipschitzSaving d) :=
  perimeter_of_moving hd hi (moving hd hc hs)

/-- The second assertion of B8.4 uses only the two-dimensional inputs. -/
theorem planar_result (hi : Slice.LineBound) (hb : BandInput 2)
    (hc : 0 < C) (hs : SurfaceFacts 2 C) : AnisotropicPlane :=
  planar_from_axes hb hi (perimeter_results le_rfl hi hc hs).1

end Geom

end DrumProof.Grid.Frequency
