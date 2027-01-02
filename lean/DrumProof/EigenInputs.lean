-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.RowSpectrum
public import DrumProof.WallEigen
public import DrumProof.EigenDensity
public import DrumProof.SingularAccuracy
public import DrumProof.WallFirstGap
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

open Barrier Phase Module

variable {m N : ℕ} {D K : Set (E m)} {hD : MeasurableSet D} {hK : MeasurableSet K}
    {σ : Measure (E m)} {u c p t : ℝ}

/-- The strict singular count of the difference tested on arbitrary
finite-dimensional subspaces. No choice of singular vectors is needed. -/
def SpectralTail (D : Set (E m)) (hD : MeasurableSet D)
    (R : sectionSpace hD →ₗ[ℝ] sectionSpace hD) (k : ℕ) (p t : ℝ) : Prop :=
  ∀ s : ℝ, 0 < s → s ≤ t → ∀ U : Submodule ℝ (sectionSpace hD),
    FiniteDimensional ℝ U →
    (∀ x ∈ U, x ≠ 0 → s^8 * ‖x‖ < ‖(R-rawOperator hD) x‖) →
    (finrank ℝ U : ℝ) ≤ p * logCost k s

/-- Low modes with the variational comparison on smooth tests, a density
bound on the discarded region, and a separate singular count. -/
structure LowModes (hD : MeasurableSet D) (hK : MeasurableSet K)
    (σ : Measure (E m)) (k : ℕ) (p C t : ℝ) where
  N : ℕ
  v : Fin N → ℝ
  e : Fin N → sectionSpace hD
  positive : ∀ i, 0 ≤ v i
  upper : ∀ i, v i ≤ 1
  ortho : Orthonormal ℝ e
  bound : ∀ x ∈ core hD, barrierForm σ x ≤ ∑ i, Barrier.mass (v i)*⟪e i,x⟫_ℝ^2
  density : ∀ᵐ x ∂volume.restrict (D \ K), ∑ i, ((e i).val x)^2 ≤ C
  tail : SpectralTail D hD (eigRoot e v) k p t

theorem low_wall (hD : MeasurableSet D) (hK : MeasurableSet K)
    (hf : volume D ≠ ⊤) (hp : 0 ≤ p)
    (w : LowModes hD hK σ (m+3) p c t)
    (h : half w.v ≤ u) :
    Nonempty (WallData hD hK σ u (2*p) (c * vol (D \ K)) t) := by
  refine ⟨⟨eigRoot w.e w.v,eigRoot_symm _ _,eigRoot_pos _ _,
    eigRoot_contract _ _ w.ortho w.positive,?_,?_,
    eigRoot_density hD hK hf w.e w.v w.positive w.density,?_⟩⟩
  · intro x hx
    rw [eigRoot_square w.e w.v w.ortho]
    exact w.bound x hx
  · intro ι _ e he
    exact (eigRoot_trace _ _ w.ortho he).trans h
  intro s hs hs'
  have h₀ : 0 ≤ logCost (m+3) s := zero_le_one.trans (logCost_ge_one _ _)
  exact singular_accuracy (rawOperator hD) (eigRoot w.e w.v)
    (sectionMetric hD).operator_symm (eigRoot_symm _ _)
    (fun U hU hu => Nat.le_floor (w.tail s hs hs' U hU hu)) hs
    (Nat.floor_le (mul_nonneg hp h₀))

theorem WallData.weaken {p' c' u' : ℝ} (w : WallData hD hK σ u p c t)
    (hu : u ≤ u') (hp : p ≤ p') (hc : c ≤ c') :
    Nonempty (WallData hD hK σ u' p' c' t) := by
  obtain ⟨v⟩ := w.increase hp
  exact ⟨{ v with trace := fun he => (v.trace he).trans hu
                  density := fun n y hy => (v.density n y hy).trans hc }⟩

end DrumProof.Grid.Frequency
