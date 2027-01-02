-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.WindowMask

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory
open scoped InnerProductSpace

set_option autoImplicit false

variable {m : ℕ} {D T U : Set (E m)}

/-- If U covers D inside T, the residual outside T controls the part of D missed by U. -/
theorem section_split (hD : MeasurableSet D) (hT : MeasurableSet T) (hU : MeasurableSet U)
    (h : D ∩ T ⊆ U) (x : FourierSpace m) :
    ‖(sectionMetric hD).Q x‖ ≤ ‖(sectionMetric hU).Q x‖ + ‖residual hT x‖ := by
  let p := sectionMetric (hD.diff hU)
  have hd : Disjoint T (D \ U) := disjoint_left.mpr fun _ ht hu => hu.2 (h ⟨hu.1,ht⟩)
  have hz (v : sectionSpace hT) : p.Q ((sectionMetric hT).J v) = 0 := by
    apply ext_inner_right ℝ
    intro w
    rw [p.adj,inner_zero_left]
    change ⟪fourierEmbedding m v.val,fourierEmbedding m w.val⟫_ℝ = 0
    rw [(fourierEmbedding m).inner_map_map]
    exact Mask.disjoint_inner (section_support hT v) (section_support (hD.diff hU) w) hd
  have hb := p.restriction (residual hT x)
  change ‖p.Q (x - (sectionMetric hT).J ((sectionMetric hT).Q x))‖ ≤ ‖residual hT x‖ at hb
  rw [map_sub,hz,sub_zero] at hb
  apply le_of_sq_le_sq _ (add_nonneg (norm_nonneg _) (norm_nonneg _))
  refine (layer_projection hU hD x).trans ?_
  refine (add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) hb 2)).trans ?_
  rw [add_sq]
  exact add_le_add (le_add_of_nonneg_right (by positivity)) le_rfl

end DrumProof.Grid.Frequency
