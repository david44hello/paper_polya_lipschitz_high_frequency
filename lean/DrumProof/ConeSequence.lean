-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.ConeEnvelope
public import DrumProof.ConeBounds
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

namespace Cone
open scoped ComplexConjugate
variable {m : ℕ} {v y ξ : E m} {p q : E m → ℂ} {r a σ δ : ℝ}


def transfer (k : E m → ℝ) (ξ : E m) : ℂ := (beta ξ : ℂ) * 𝓕 (toC k) ξ

def Supported (v : E m) (k : E m → ℝ) : Prop :=
  Integrable k ∧ ∃ L ρ : ℝ, 0 < L ∧ 0 < ρ ∧ ∀ x, k x ≠ 0 → ‖x‖ < L ∧ ⟪x,v⟫_ℝ < -ρ

def Realizable (v : E m) (p : E m → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ k : E m → ℝ, Supported v k ∧ Decays (transfer k) ∧
    ∀ ξ, ‖transfer k ξ - p ξ‖ ≤ ε

def upperPart (p : E m → ℂ) (ξ : E m) : ℂ :=
  if 1 < kin ξ then -(p ξ).im * Complex.I else 0

def error (p : E m → ℂ) (ξ : E m) : ℝ :=
  ‖lowBand ξ - upperPart p ξ - p ξ‖

def regular (j : ℕ) : ℝ := ((j:ℝ)+1)⁻¹

def aperture (j : ℕ) (ξ : E m) := min 1 (((j:ℝ)+1) * max (1-kin ξ) 0)

def cone (v : E m) (j : ℕ) (ξ : E m) :=
  (aperture j (side v ξ):ℂ) * pair v (regular j) ξ

def model (v : E m) (k : ℕ → E m → ℝ) (j : ℕ) (ξ : E m) :=
  transfer (k j) ξ * cone v j ξ

structure Candidate (v : E m) (p : E m → ℂ) : Prop where
  realize : Realizable v p
  sym : Local.Symbol p
  fade : Decays p
  norm (ξ : E m) : ‖p ξ‖ ≤ 1
  zero (ξ : E m) : kin ξ = 1 → p ξ = 0

end Cone

end DrumProof.Grid.Frequency
