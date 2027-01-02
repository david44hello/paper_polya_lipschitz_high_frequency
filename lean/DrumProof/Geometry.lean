-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.Spectrum
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

@[expose] public noncomputable section
namespace DrumProof
open MeasureTheory Set
open scoped Pointwise ENNReal InnerProductSpace

variable {d : ℕ}

def overlap (U : Set (E d)) (e : E d) (t : ℝ) := vol (U ∩ shift U (t • e))

end DrumProof
