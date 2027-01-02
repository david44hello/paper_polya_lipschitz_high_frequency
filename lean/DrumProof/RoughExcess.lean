-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.CoreRestriction
public import DrumProof.DeletionBound
public import DrumProof.WallForm
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real
open scoped ENNReal

set_option autoImplicit false

namespace Rough

/-- Restrict to Z by masking the section extended by zero off S. -/
def pickup {m : ℕ} {S Z : Set (E m)} (hS : MeasurableSet S) (hZ : MeasurableSet Z) :
    sectionSpace hS →ₗ[ℝ] sectionSpace hZ :=
  extraMap hS hZ

theorem pickup_eq {m : ℕ} {S K : Set (E m)} (hS : MeasurableSet S) (hk : MeasurableSet K)
    (v : sectionSpace hS) :
    (pickup hS (hS.diff hk) v).val = v.val - mask hk v.val := by
  have he : mask hk v.val = v.val - (pickup hS (hS.diff hk) v).val := split_core hS hk v
  rw [he,sub_sub_cancel]

/-- The number of conditions controlling the pickup depends only on the volume of Z. -/
theorem conditions (m : ℕ) [NeZero m] :
    ∃ C : ℝ, 0 < C ∧ ∀ {S Z : Set (E m)} (hS : MeasurableSet S), volume S ≠ ⊤ →
      ∀ hZ : MeasurableSet Z, volume Z ≠ ⊤ →
        ∃ (n : ℕ) (D : sectionSpace hS →ₗ[ℝ] (Fin n → ℝ)), (n : ℝ) ≤ C*vol Z ∧
          ∀ v ∈ core hS, D v = 0 → ‖pickup hS hZ v‖ ≤ 6*wallControl (1/4) (volume.restrict Z) v := by
  refine ⟨max 1 (lowCost m),zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro S Z hS hf hZ hz
  obtain ⟨n,hn,D,hD⟩ := deletion_conditions hS hf hZ hz Subset.rfl
    (show (0:ℝ) < 1/4 by norm_num) (by norm_num)
  refine ⟨n,D,hn.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (vol_nonneg Z)),?_⟩
  intro v hv hd
  have hc : 3/√(1/4) = 6 := by norm_num
  rw [← hc]
  exact hD v hv hd

end Rough

end DrumProof.Grid.Frequency
