-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.PartitionTransfer
public import DrumProof.SampleSum
public import DrumProof.PartitionCount
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Mask.Partition
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

open Phase Phase.Channel Frequency ProjectionLoss PhysicalSlice Module

variable {d : ℕ} [NeZero (d-1)] {F Z : Set (E d)} {e : E d} {f : Frame e}
    {I : Index d → Set ℝ} {H α ε q r γ M A J ρ : ℝ}
    {V : Submodule ℝ (E d → ℝ)} {p : ℝ → ℝ} {x : ℕ → ℝ}
    (w : Partition F f I H α p V) (a : Prototype d α H γ ε q r)
    (g : Prototype.Rates d γ A) (hz : BoxUnion Z) (he : ‖e‖ = 1) (v : w.Slices x)

include g hz he in
theorem sampled_dimension [FiniteDimensional ℝ V] (hi : Activation F f H α I)
    (hx : w.Admissible x) (hv : V ≤ testFunctions F)
    (hε : ε ≤ 1/8) (hq : q ≤ 1/2) (hr : r ≤ q/4) (hγ : γ ≤ 1/8)
    (hm : 0 < M) (ha : 0 ≤ A) (hp : ∀ t, 0 ≤ p t)
    {n : ℕ} (D : V →ₗ[ℝ] (Fin n → ℝ))
    (hc : π*n ≤ potentialRate d M γ J * vol Z +
      ∑ i : Fin w.n, w.width i * charge A (2*α*H^(d-1)) (activeCount I (x i)) (p (x i)))
    (hD : ∀ z, D z = 0 → z ≠ 0 → w.chordAction a v Z M J z < 0) :
    π * finrank ℝ V ≤ (potentialRate d M γ J + 12*M*|lowCost (d-1)|)*vol Z +
      ∑ i : Fin w.n, w.width i *
        (π*weyl d*vol (sectionAt F f (x i)) - gain ε q r γ A (2*α*H^(d-1)) * activeCount I (x i) +
          activeCount (partialTimes F f H I) (x i) + 13*A*p (x i)) := by
  refine Sample.sum_bound (k := 3*M) (width := fun i => w.width i) (w.atNode a g hz he J v) D
    hε hq hr a.scale.kinetic hγ (by positivity) ha (fun _ => hp _)
    (fun i => sub_pos.mpr (w.step _ i.isLt)) ?_ ?_
  · linarith only [hc,w.potential_sum a g hz he J v hm]
  refine w.transfer_on_kernel a g hz he v hi hx hv hε hγ (LinearMap.ker D) ?_
  intro z hne
  exact hD z.val z.property (fun h => hne (Subtype.ext h))

end DrumProof.Grid.Mask.Partition
