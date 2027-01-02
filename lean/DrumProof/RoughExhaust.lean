-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.BoundaryTrial
public import DrumProof.LongVolume
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric

set_option autoImplicit false

namespace Rough

/-- Capture the trial space in one ball, then exhaust the axis by symmetric intervals. -/
theorem finish {d n : ℕ} [NeZero (d-1)] {F : Set (E d)} (ho : IsOpen F)
    (ht : Trial F 1 n) {e : E d} (f : Frame e) (he : ‖e‖ = 1)
    {γ J ℓ : ℝ} (hg : 0 < γ) (hj : √2 ≤ J) (hcut : 3 ≤ γ*(J^2-1)) (hl : 0 < ℓ)
    {r : ℝ → ℝ} (hi : Integrable r)
    (h : ∀ G : Set (E d), IsOpen G → Bornology.IsBounded G → G ⊆ F →
      ∀ a b : ℝ, ℓ ≤ b-a →
      ∀ (V : Submodule ℝ (E d → ℝ)) [FiniteDimensional ℝ V] (hv : V ≤ testFunctions G),
        ∀ L : Mask.Coordinates V, ∀ τ : ℝ, 0 < τ →
          TrialSegment f hv (hemisphere (d-1)) ∅ γ (1/4) 1 J L τ a b (∫ x in Ioc a b, r x)) :
    π*n ≤ ∫ x, r x := by
  obtain ⟨V,hfin,hV,hn,hE⟩ := ht
  obtain ⟨N,hN⟩ := (eventually_le_testFunctions_inter_ball hV).exists
  let G := F ∩ ball 0 (N : ℝ)
  have htG : Trial G 1 n := ⟨V,hfin,hN,hn,hE⟩
  have hb : Bornology.IsBounded G := isBounded_ball.subset inter_subset_right
  have hc : AECover (volume : Measure ℝ) atTop (fun i : ℝ => Ioc (-i) i) :=
    aecover_Ioc tendsto_neg_atTop_atBot tendsto_id
  refine ge_of_tendsto (hc.integral_tendsto_of_countably_generated hi) ?_
  filter_upwards [eventually_ge_atTop (N : ℝ),eventually_ge_atTop ℓ] with i hNi hli
  have hlen : ℓ ≤ i - -i := by linarith only [hl,hli]
  have hsub : G ⊆ ball 0 i := inter_subset_right.trans (ball_subset_ball hNi)
  exact boundary_finish htG f he hg hj hcut (sub_pos.mp (hl.trans_le hlen))
    (fun _ hx => section_inside f hsub he hx)
    (h G (ho.inter isOpen_ball) hb inter_subset_left (-i) i hlen)

end Rough

end DrumProof.Grid.Frequency
