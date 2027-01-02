-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.GeomData
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency.Geom
open Set MeasureTheory Filter Metric
open scoped symmDiff

set_option autoImplicit false

/-- Translating the error region by the negative dilated center gives the tangent test. -/
theorem from_error {m : ℕ} {F : Set (E m)} {p n : E m}
    (hn : ‖n‖ = 1) {k R a : ℝ} (hk : 0 < k) (h : planeError F p n R k < a) :
    Rough.regular (dilateSet k F) R a (k • p) := by
  refine ⟨n, hn, ?_⟩
  have heq : shift (ball (k • p) R ∩ (dilateSet k F ∆ Rough.halfspace (k • p) n))
      (-(k • p)) = ball (0 : E m) R ∩ (enlarged F p k ∆ Rough.halfspace 0 n) := by
    ext x
    have hx : k⁻¹ • (x + k • p) = p + k⁻¹ • x := by
      rw [smul_add, inv_smul_smul₀ hk.ne', add_comm]
    simp only [shift_preimage, mem_preimage, neg_neg, mem_inter_iff, mem_ball,
      dist_eq_norm, mem_symmDiff, dilateSet, enlarged, Rough.halfspace, mem_ofPred_eq,
      add_sub_cancel_right, sub_zero, hx]
  rw [vol, ← measure_shift _ (-(k • p)), heq]
  exact h

theorem Tangent.eventually {m : ℕ} {F : Set (E m)} {p n : E m}
    (h : Tangent F p n) {R a : ℝ} (hr : 0 < R) (ha : 0 < a) :
    ∀ᶠ k : ℝ in atTop, Rough.regular (dilateSet k F) R a (k • p) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), (h.2 R hr).eventually (gt_mem_nhds ha)]
    with k hk he using from_error h.1 hk he

end DrumProof.Grid.Frequency.Geom
