-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.SmallSegment
public import DrumProof.VolumePrice
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

open Barrier Module
open scoped ContDiff

/-- The restriction parameters are fixed after the buffer width.
The lower comparison and kinetic parameter depend only on t. -/
structure SlabScale (m : ℕ) (t η : ℝ) where
  C : ℝ
  ζ : ℝ
  R : ℝ
  b : ℝ
  positive : 0 < ζ
  large : 2 ≤ R
  tail : 256 ≤ R*ζ^2
  penalty : 16 ≤ b*ζ^2
  coeff : 1/4 ≤ b
  small : 3*excess t (t^5) (1+C^2) ζ ≤ (t^2/1000)*t/8
  cutoff : ∀ K D : Set (E m), Bornology.IsBounded K → thickening η K ⊆ D →
    ∃ θ : E m → ℝ, ContDiff ℝ ∞ θ ∧
      (∀ x, 0 ≤ θ x ∧ θ x ≤ π/2 ∧ ‖gradient θ x‖ ≤ C) ∧
      (∀ x ∈ K, θ x = 0) ∧ tsupport (fun x => cos (θ x)) ⊆ D

variable {m : ℕ} {t η : ℝ}

theorem scale_exists (m : ℕ) (ht : 0 < t) (ht' : t ≤ 1/250) (hη : 0 < η) :
    Nonempty (SlabScale m t η) := by
  obtain ⟨C,_,hC⟩ := smooth_wall_cut m hη
  obtain ⟨ζ,hζ,hsmall⟩ := choose_restriction ht ht' (show 0 ≤ 1+C^2 by positivity)
  refine ⟨⟨C,ζ,max 2 (256/ζ^2),max (1/4) (16/ζ^2),hζ,le_max_left _ _,
    ?_,?_,le_max_left _ _,hsmall,hC⟩⟩
  · exact (div_le_iff₀ (by positivity)).mp (le_max_right _ _)
  exact (div_le_iff₀ (by positivity)).mp (le_max_right _ _)

namespace SlabScale

theorem bpos (g : SlabScale m t η) : 0 < g.b :=
  lt_of_lt_of_le (by norm_num) g.coeff

theorem power (ht : 0 < t) (ht' : t ≤ 1/250) : t^5 ≤ 1/4 :=
  (pow_le_of_le_one ht.le (by linarith) (by decide)).trans (by linarith)

variable [NeZero m] (g : SlabScale m t η)

def move := moveRate m (t^5) (t^2/1000) g.R g.ζ g.b

theorem move_nonneg (ht : 0 < t) : 0 ≤ g.move :=
  moveRate_nonneg _ (by positivity) (by positivity) g.bpos.le

end SlabScale

def stationary (m : ℕ) [NeZero m] (t u p r c : ℝ) :=
  fixedRate m u (t^5) p r t (t^2/1000) c

def potentialCost (m : ℕ) (t M : ℝ) := localRate m (t^2/1000) (3*M)

end DrumProof.Grid.Frequency
