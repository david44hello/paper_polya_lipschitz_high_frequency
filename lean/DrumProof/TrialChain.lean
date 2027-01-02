-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.SlabTrial
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

open Phase.Channel Module

set_option autoImplicit false

variable {d : ℕ} {F Z : Set (E d)} {e : E d}
    {V : Submodule ℝ (E d → ℝ)} {γ b M J : ℝ}

/-- Chain adjacent trial segments and charge the volume term once over the full span. -/
theorem trial_chain [NeZero (d-1)] (f : Frame e) (he : ‖e‖ = 1)
    (hz : BoxUnion Z) (hv : Negative F Z M V) (hg : 0 < γ) (hb : 0 < b)
    (hm : 0 < M) (hj : √2 ≤ J) (hcut : 3*M ≤ γ*(J^2-1))
    {n : ℕ} (a : ℕ → ℝ) (ha : ∀ i < n, a i < a (i+1)) (hspan : a 0 < a n)
    (hdom : ∀ x, (sectionAt F f x).Nonempty → x ∈ Ioo (a 0) (a n))
    (c : ℕ → ℝ) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ i < n, ∀ L : Mask.Coordinates V, ∀ τ : ℝ, 0 < τ →
      TrialSegment f hv.2.1 (hemisphere (d-1)) Z γ b M J L τ (a i) (a (i+1))
        (c i + D * volumePrice Z f (a i) (a (i+1)))) :
    π * finrank ℝ V ≤ (∑ i ∈ Finset.range n, c i) + (D + potentialRate d M γ J) * vol Z := by
  refine le_trans (finish_segments (T := hemisphere (d-1))
    (c := (∑ i ∈ Finset.range n, c i) + D * volumePrice Z f (a 0) (a n))
    f he hz hv hg hb hm hj hcut hspan hdom ?_) ?_
  · intro L τ hτ
    have chain (k : ℕ) (hk : k < n) :
        a 0 < a (k+1) ∧
        TrialSegment f hv.2.1 (hemisphere (d-1)) Z γ b M J L τ (a 0) (a (k+1))
          ((∑ i ∈ Finset.range (k+1), c i) + D * volumePrice Z f (a 0) (a (k+1))) := by
      induction k with
      | zero =>
        refine ⟨ha 0 hk, ?_⟩
        rw [Finset.sum_range_succ, Finset.sum_range_zero, zero_add (c 0)]
        exact h 0 hk L τ hτ
      | succ k ih =>
        obtain ⟨hl, hp⟩ := ih (lt_trans (Nat.lt_succ_self k) hk)
        have hs := ha (k+1) hk
        refine ⟨hl.trans hs, ?_⟩
        rw [Finset.sum_range_succ, volumePrice_add hz he f hl.le hs.le, mul_add,
          add_add_add_comm]
        exact hp.trans (h (k+1) hk L τ hτ) he hz hl.le hs.le
    cases n with
    | zero => exact (lt_irrefl _ hspan).elim
    | succ k => exact (chain k (Nat.lt_succ_self k)).2
  · rw [add_mul, ← add_assoc]
    exact add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (volumePrice_le hz he f hspan.le) hD)) le_rfl

end DrumProof.Grid.Frequency
