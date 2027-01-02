-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.CopyRegion
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

set_option autoImplicit false

variable {n : ℕ} {H : ℝ} {s : Finset (Row n)} {k : ℤ}

/-- The open row approaches its left endpoint along the first axis, while
the endpoint itself lies in the row void. -/
private theorem leftEndpoint_mem_frontier (hH : 0 < H) (hs : separatedRows s)
    (hk : ∀ p ∈ s, p.1 0 = k) {p : Row n} (hp : p ∈ s) {z : E n} (hz : z ∈ baseCube H p) :
    (firstFrame n).point (sInf p.2,z) ∈ frontier (joined H s) := by
  have hline : MapsTo (fun x : ℝ => (firstFrame n).point (x,z)) p.2 (joined H s) :=
    fun _ hx => baseRegion_subset_joined hs (in_region.mpr ⟨p,hp,hx,hz⟩)
  have hlt : sInf p.2 < sSup p.2 := sub_pos.mp (lt_of_lt_of_le zero_lt_one (hs.1 p hp).2)
  rw [(hs.1 p hp).1] at hline
  have hc := hline.closure ((firstFrame n).continuous_point.comp
    (continuous_id.prodMk continuous_const))
  rw [closure_Ioo hlt.ne] at hc
  exact ⟨hc ⟨le_rfl,hlt.le⟩, fun hx => interior_subset hx
    (subset_closure (leftEndpoint_mem_rowVoid hH hs hk hp hz))⟩

/-- The left wall measure is concentrated on the frontier of the joined region. -/
theorem leftWalls_frontier (hH : 0 < H) (hs : separatedRows s)
    (hk : ∀ p ∈ s, p.1 0 = k) : ∀ᵐ x ∂leftWalls H s, x ∈ frontier (joined H s) := by
  rw [leftWalls, ae_finsetSum_measure_iff]
  intro p hp
  have hm : Measurable (fun z : E n => (firstFrame n).point (sInf p.2,z)) :=
    (firstFrame n).continuous_point.measurable.comp (measurable_const.prodMk measurable_id)
  have hb : MeasurableSet (baseCube H p) :=
    (cube_open (d := n+1) H (fun i => p.1 i.succ)).measurableSet
  refine (ae_map_iff (μ := volume.restrict (baseCube H p)) hm.aemeasurable
    (p := fun x => x ∈ frontier (joined H s)) isClosed_frontier.measurableSet).mpr ?_
  filter_upwards [ae_restrict_mem hb] with z hz
  exact leftEndpoint_mem_frontier hH hs hk hp hz

end DrumProof.Grid.Frequency
