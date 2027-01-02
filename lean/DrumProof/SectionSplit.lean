-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.SectionCoreMaps
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory
open scoped InnerProductSpace

set_option autoImplicit false

variable {m : ℕ} {D S : Set (E m)}

/-- The section pairing splits over the two pieces of D cut out by S. -/
theorem split_pair (hD : MeasurableSet D) (hS : MeasurableSet S) (u v : FourierSpace m) :
    ⟪(sectionMetric hD).Q u,(sectionMetric hD).Q v⟫_ℝ =
      ⟪(sectionMetric (hD.inter hS)).Q u,(sectionMetric (hD.inter hS)).Q v⟫_ℝ +
      ⟪(sectionMetric (hD.diff hS)).Q u,(sectionMetric (hD.diff hS)).Q v⟫_ℝ := by
  rw [← sectionRestrict_Q hD (hD.inter hS) inter_subset_left u,
      ← sectionRestrict_Q hD (hD.inter hS) inter_subset_left v,
      ← sectionRestrict_Q hD (hD.diff hS) sdiff_subset u,
      ← sectionRestrict_Q hD (hD.diff hS) sdiff_subset v]
  let a := (sectionMetric hD).Q u
  let b := (sectionMetric hD).Q v
  change ⟪a.val,b.val⟫_ℝ =
    ⟪mask (hD.inter hS) a.val,mask (hD.inter hS) b.val⟫_ℝ +
    ⟪mask (hD.diff hS) a.val,mask (hD.diff hS) b.val⟫_ℝ
  rw [L2.inner_def,L2.inner_def,L2.inner_def,
      ← integral_add (L2.integrable_inner (𝕜 := ℝ) _ _) (L2.integrable_inner _ _)]
  apply integral_congr_ae
  filter_upwards [mask_ae (hD.inter hS) a.val,mask_ae (hD.inter hS) b.val,
    mask_ae (hD.diff hS) a.val,mask_ae (hD.diff hS) b.val,section_support hD a]
    with x ha hb ha' hb' hs
  rw [ha,hb,ha',hb']
  by_cases hd : x ∈ D
  · by_cases hx : x ∈ S <;> simp [hd,hx]
  simp [hd,hs hd]

/-- A vector extended from S outside D has zero adjoint restriction to D. -/
theorem outside_zero (hD : MeasurableSet D) (hS : MeasurableSet S)
    (v : sectionSpace (hS.diff hD)) :
    (sectionMetric hD).Q ((sectionMetric (hS.diff hD)).J v) = 0 := by
  apply ext_inner_right ℝ
  intro w
  rw [(sectionMetric hD).adj,inner_zero_left]
  change ⟪fourierEmbedding m v.val,fourierEmbedding m w.val⟫_ℝ = 0
  rw [(fourierEmbedding m).inner_map_map,L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [section_support (hS.diff hD) v,section_support hD w] with x hv hw
  by_cases hx : x ∈ D
  · simp [hv (fun h => h.2 hx)]
  simp [hw hx]

end DrumProof.Grid.Frequency
