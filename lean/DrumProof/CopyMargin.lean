-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.CopiedRows
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

set_option autoImplicit false

variable {n : ℕ} {H η : ℝ} {s : Finset (Row n)}

/-- The neighboring copies of the lengthened rows cover the entire open
η-neighborhood of the joined rows, including the transverse grid walls. -/
theorem copied_margin (hη : 0 < η) (hη' : η < 1) (hH : 10 ≤ H) (hs : separatedRows s) :
    thickening η (joined H s) ⊆ copied H η s := by
  have hηH : η ≤ H := by linarith
  have hpos := hη.trans_le hηH
  have hd : Dense (clearPoints H n) := volume.dense_of_ae (clearPoints_ae n hpos)
  refine interior_maximal ?_ isOpen_thickening
  refine (hd.open_subset_closure_inter isOpen_thickening).trans (closure_mono ?_)
  rintro v ⟨hv,⟨x,z,rfl,hz⟩⟩
  have hb := thickening_subset_of_subset η (joined_subset_closure_baseRegion hpos) hv
  rw [thickening_closure] at hb
  obtain ⟨v',hv',hdist⟩ := mem_thickening_iff.mp hb
  have hc : v' ∈ clearPoints H n := by
    obtain ⟨p,_,⟨y,w⟩,⟨_,hw⟩,rfl⟩ := mem_iUnion₂.mp hv'
    exact ⟨y,w,rfl,_,hw⟩
  obtain ⟨y,w,rfl,hw⟩ := hc
  obtain ⟨hxy,a,z',ha,he⟩ := near_cell (n := n) hη hηH hz hw hdist
  obtain ⟨p,hp,hy,hz'⟩ := in_region.mp ((he s).mpr hv')
  refine mem_iUnion.mpr ⟨a,_,?_,sub_add_cancel _ _⟩
  rw [ha]
  refine mem_iUnion₂.mpr ⟨p,hp,(x,z'),⟨?_,hz'⟩,rfl⟩
  rw [(hs.1 p hp).1] at hy
  obtain ⟨hl,hu⟩ := abs_lt.mp hxy
  exact ⟨by linarith only [hy.1,hl,hη],by linarith only [hy.2,hu,hη]⟩

end DrumProof.Grid.Frequency
