-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.ConeData
public import DrumProof.LocalModels
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

namespace Cone
open scoped ComplexConjugate
variable {m : ℕ} {v y ξ : E m} {p q : E m → ℂ} {r a σ δ : ℝ}

open Local

def Decays (p : E m → ℂ) := Tendsto p (cocompact (E m)) (𝓝 0)

def lowBand (ξ : E m) : ℂ := symbol ξ

/-- A directional kernel and its signed high-frequency model. The
opposite direction uses the reflection of the same kernel. -/
structure Target (m : ℕ) (δ : ℝ) where
  k : E m → ℝ
  p : E m → ℂ
  h : E m → ℂ
  integrable : Integrable k
  symbol_p : Symbol p
  decay_p : Decays p
  formula (ξ : E m) : p ξ = (beta ξ : ℂ)*𝓕 (toC k) ξ
  symbol_h : Symbol h
  decay_h : Decays h
  norm_h (ξ : E m) : ‖h ξ‖ ≤ 1
  zero_h (ξ : E m) : kin ξ ≤ 1 → h ξ = 0
  odd_h (ξ : E m) : conj (h ξ) = -h ξ
  near (ξ : E m) : ‖lowBand ξ - h ξ - p ξ‖ ≤ δ

def Target.Faces (b : Target m δ) (v : E m) (L ρ : ℝ) : Prop :=
  ∀ x, b.k x ≠ 0 → ‖x‖ < L ∧ ⟪x,v⟫_ℝ < -ρ

def Targets (m : ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ v : E m, ‖v‖ = 1 →
    ∃ (b : Target m δ) (L ρ : ℝ), 0 < L ∧ 0 < ρ ∧ b.Faces v L ρ

def ListTargets (m : ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ (n : ℕ) (b : Fin n → Target m δ) (L ρ : ℝ),
    0 < L ∧ 0 < ρ ∧ ρ ≤ 1 ∧ ∀ v : E m, ‖v‖ = 1 → ∃ i, (b i).Faces v L ρ

end Cone

end DrumProof.Grid.Frequency
