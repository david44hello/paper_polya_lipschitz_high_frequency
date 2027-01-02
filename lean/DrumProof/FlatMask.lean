-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.FlatGeometry
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

namespace Flat

variable {m : ℕ} {D S H : Set (E m)}

/-- Removing D from both output regions costs at most twice its energy. -/
lemma discard (hD : MeasurableSet D) (hS : MeasurableSet S) (hH : MeasurableSet H)
    (x : FourierSpace m) {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) :
    ‖Boundary.output hS.compl x‖^2 + c * ‖Boundary.output hH x‖^2 ≤
      ‖Boundary.output (hS.compl.diff hD) x‖^2 + c * ‖Boundary.output (hH.diff hD) x‖^2 +
        2 * ‖Boundary.output hD x‖^2 := by
  have bound {A : Set (E m)} (hA : MeasurableSet A) :
      ‖Boundary.output hA x‖^2 ≤
        ‖Boundary.output (hA.diff hD) x‖^2 + ‖Boundary.output hD x‖^2 := by
    unfold Boundary.output
    refine (mask_sq_mono hA _ ((hA.diff hD).union hD) (by tauto_set)).trans ?_
    exact mask_union_sq (hA.diff hD) hD _
  linarith only [bound hS.compl,mul_le_mul_of_nonneg_left (bound hH) hc,
    mul_le_of_le_one_left (sq_nonneg ‖Boundary.output hD x‖) hc']

theorem mask_weight (hD : MeasurableSet D) (u : RealSpace m) :
    ‖mask hD u‖^2 = ∫ x in D, u x ^ 2 := by
  simpa only [Real.norm_eq_abs,sq_abs] using mask_sq hD u

end Flat

end DrumProof.Grid.Frequency
