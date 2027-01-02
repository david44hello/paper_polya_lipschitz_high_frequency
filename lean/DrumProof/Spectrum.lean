-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.Definitions

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.Algebra.Support
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Data.Set.Card

@[expose] public noncomputable section
namespace DrumProof
open MeasureTheory Set
open scoped ContDiff ENNReal

variable {d : ℕ}

/-- An open set `U ⊂ ℝ^d` of positive finite Lebesgue measure `0 < |U| < ∞`. -/
def IsFiniteVolOpen {d : ℕ} (U : Set (E d)) : Prop :=
  IsOpen U ∧ 0 < volume U ∧ volume U < ⊤

/-- A bounded open set `U ⊂ ℝ^d` of positive Lebesgue measure. -/
def IsBoundedPosOpen {d : ℕ} (U : Set (E d)) : Prop :=
  IsOpen U ∧ Bornology.IsBounded U ∧ 0 < volume U
/-- Translate `U + y = {x : x - y ∈ U}`. -/
def translateSet {d : ℕ} (U : Set (E d)) (y : E d) : Set (E d) :=
  {x : E d | x - y ∈ U}

/-- Dilation `r U = {x : r⁻¹ • x ∈ U}` for `r > 0`. -/
def dilateSet {d : ℕ} (r : ℝ) (U : Set (E d)) : Set (E d) :=
  {x : E d | r⁻¹ • x ∈ U}

/-! ## 2. Real Dirichlet test functions, variational eigenvalues, counts, and Riesz means -/

/-- Real `L²` inner product `∫ u v`. -/
def l2Inner {d : ℕ} (u v : E d → ℝ) : ℝ :=
  ∫ x : E d, u x * v x

def dirichletEig (U : Set (E d)) (n : ℕ) := eigenvalue U (n - 1)

open Classical in
def heatTrace (U : Set (E d)) (t : ℝ) : ℝ :=
  if U = ∅ then 0 else ∑' k, Real.exp (-t * eigenvalue U k)

end DrumProof
