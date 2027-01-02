-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.ConeProof
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

namespace Rough
open Local Flat Boundary
variable {m : ℕ} {S D K T : Set (E m)} {w c t θ H ρ s γ : ℝ}

/-- Only the geometric comparison section enters the plane hypothesis.
The input may extend into a thin neighborhood of that section. -/
def Face (A : Operator m) (w c t H ρ : ℝ) : Prop :=
  ∀ K D : Set (E m), ∀ hk : IsOpen K, ∀ hd : IsOpen D,
    (∀ x, Zone K H x → x ∉ D → Plane K H ρ x) →
    ∀ {T : Set (E m)} (htest : MeasurableSet T), volume T ≠ ⊤ →
    (∀ p ∈ T, ∃ z ∈ K, dist p z < ρ) →
    ∀ u ∈ core htest, ∀ g : RealSpace m, Signal u.val g →
    massOn (hk.measurableSet.compl.diff hd.measurableSet) (A g) +
      c*massOn ((tube_measurable K (3*w)).diff hd.measurableSet) (A g) ≤
      Local.upperEnergy g + t*‖g‖^2

/-- A change of at most 2sW in the low output affects its squared
norm on any measurable region by at most 6sW², for s ≤ 1. -/
theorem mass_change {W : ℝ} (hS : MeasurableSet S) (hs : 0 < s) (hu : s ≤ 1)
    {x y : RealSpace m} (hx : ‖x‖ ≤ W) (hy : ‖y‖ ≤ (1+s)*W)
    (he : ‖x-y‖ ≤ 2*s*W) :
    massOn hS x ≤ massOn hS y + 6*s*W^2 := by
  have hw := (norm_nonneg _).trans hx
  have h (u : RealSpace m) : ‖mask hS u‖ ≤ ‖u‖ := by
    rw [← section_real]
    exact ((sectionMetric hS).restriction _).trans_eq ((fourierEmbedding m).norm_map _)
  have hsub := (h (x-y)).trans he
  rw [map_sub] at hsub
  have hsum : ‖mask hS x‖ + ‖mask hS y‖ ≤ 3*W := by
    linarith only [h x,h y,hx,hy,mul_le_mul_of_nonneg_right hu hw]
  have hd := (abs_le.mp ((abs_norm_sub_norm_le _ _).trans hsub)).2
  have hprod := mul_le_mul_of_nonneg_left hd (add_nonneg (norm_nonneg (mask hS x)) (norm_nonneg (mask hS y)))
  have hprod' := mul_le_mul_of_nonneg_right hsum (show 0 ≤ 2*s*W by positivity)
  unfold massOn
  linarith only [hprod,hprod']

theorem combine {V : Type} [AddCommGroup V] [Module ℝ V] {m n : ℕ}
    (A : V →ₗ[ℝ] (Fin m → ℝ)) (B : V →ₗ[ℝ] (Fin n → ℝ)) :
    ∃ D : V →ₗ[ℝ] (Fin (m+n) → ℝ), ∀ v, D v = 0 → A v = 0 ∧ B v = 0 := by
  have hd : finrank ℝ ((Fin m → ℝ) × (Fin n → ℝ)) = m+n := by simp [finrank_prod]
  let e := (finBasisOfFinrankEq ℝ _ hd).equivFun
  refine ⟨e.toLinearMap.comp (A.prod B),?_⟩
  intro v hv
  have hz : (A v,B v) = 0 := e.injective (by rw [map_zero]; exact hv)
  exact ⟨congrArg Prod.fst hz,congrArg Prod.snd hz⟩

end Rough

end DrumProof.Grid.Frequency
