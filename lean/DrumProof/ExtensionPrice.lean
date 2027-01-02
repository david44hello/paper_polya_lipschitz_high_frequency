-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.RankDifference
public import DrumProof.ExtensionEnergy
public import DrumProof.SmallDefect
import Mathlib.Tactic

@[expose] public noncomputable section
set_option autoImplicit false

namespace DrumProof.Barrier
open Module
open scoped InnerProductSpace

variable {H D : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D]

/-- The extension satisfies the shifted comparison, and its compression differs
from B by a scaled contraction of rank at most that of the original defect. -/
theorem extend_price (p : Compression D H) (B : D →ₗ[ℝ] D)
    [FiniteDimensional ℝ (LinearMap.range (p.cut p.free - B))]
    (hb : B.IsSymmetric) (hB : ∀ x, 0 ≤ ⟪B x,x⟫_ℝ ∧ ⟪B x,x⟫_ℝ ≤ 2*‖x‖^2)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/250) :
    ∃ T : H →ₗ[ℝ] H, T.IsSymmetric ∧
      (∀ x, (t^2/1000) * ⟪p.free x,x⟫_ℝ ≤ ⟪T x,x⟫_ℝ ∧ ⟪T x,x⟫_ℝ ≤ 3*‖x‖^2) ∧
      (∀ x, p.Q x = 0 → ⟪T x,x⟫_ℝ ≤ ⟪p.free x,x⟫_ℝ) ∧
      (∀ x, ‖B x‖^2 + 2*t^2*⟪B x,x⟫_ℝ ≤
        ‖p.cut T x‖^2 + t/4 * ⟪p.cut T x,x⟫_ℝ) ∧
      FiniteDimensional ℝ (LinearMap.range (T-p.free)) ∧
      finrank ℝ (LinearMap.range (T-p.free)) ≤
        3*finrank ℝ (LinearMap.range (p.cut p.free - B)) ∧
      (∀ x, ‖p.cut T x - B x‖ ≤ (t^2/1000)*‖x‖) ∧
      FiniteDimensional ℝ (LinearMap.range (p.cut T - B)) ∧
      finrank ℝ (LinearMap.range (p.cut T - B)) ≤
        finrank ℝ (LinearMap.range (p.cut p.free - B)) := by
  obtain ⟨T,E,hs,he,hT,hE,hcut,hout,hfE,hrE,hf,hr⟩ := p.positive_extension B hb
    (fun x => (hB x).1) (fun x => (hB x).2) (show t^2/1000 ≤ 1 by nlinarith)
  have ha : 0 ≤ t^2/1000 := by positivity
  refine ⟨T,hs,hT,hout,?_,hf,hr,?_,?_⟩
  · rw [hcut]
    exact corrected_square hb he hB hE ht (by nlinarith) ha (by nlinarith)
  · intro x
    have hx : ‖E x‖^2 ≤ ⟪E x,x⟫_ℝ := by
      simpa using norm_control he (fun y => (hE y).1) zero_lt_one
        (fun y => by simpa using (hE y).2) x
    rw [hcut,LinearMap.add_apply,add_sub_cancel_left,LinearMap.smul_apply,
      norm_smul,Real.norm_eq_abs,abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left (le_of_sq_le_sq (hx.trans (hE x).2) (norm_nonneg x)) ha
  · rw [hcut,add_sub_cancel_left]
    have h := LinearMap.range_smul_le_range E (t^2/1000)
    exact ⟨Submodule.finiteDimensional_of_le h,(Submodule.finrank_mono h).trans hrE⟩

end DrumProof.Barrier
