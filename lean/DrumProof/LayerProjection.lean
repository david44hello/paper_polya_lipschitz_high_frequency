-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.RationalLemma
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real

open scoped InnerProductSpace

variable {m : ℕ} {K T : Set (E m)} (hK : MeasurableSet K) (hT : MeasurableSet T)

theorem layer_projection (x : FourierSpace m) :
    ‖(sectionMetric hT).Q x‖^2 ≤
      ‖(sectionMetric hK).Q x‖^2 + ‖(sectionMetric (hT.diff hK)).Q x‖^2 := by
  let hD := hT.diff hK
  let v := (sectionMetric hT).Q x
  let u := extraMap hT hK v
  let w := extraMap hT hD v
  have he : u.val + w.val = v.val := by rw [show u.val = _ from split_core hT hK v]; exact sub_add_cancel _ _
  have ho : ⟪u.val,w.val⟫_ℝ = 0 := Mask.disjoint_inner (section_support hK u)
    (section_support hD w) (disjoint_left.mpr fun _ hu hw => hw.2 hu)
  have hh : ‖v‖^2 = ‖u‖^2+‖w‖^2 := by
    change ‖v.val‖^2 = ‖u.val‖^2 + ‖w.val‖^2
    rw [← he,norm_add_sq_real,ho]
    ring
  have hj : (sectionMetric hT).J v = (sectionMetric hK).J u + (sectionMetric hD).J w := by
    change fourierEmbedding m v.val = fourierEmbedding m u.val + fourierEmbedding m w.val
    rw [← map_add,he]
  have hs : ‖v‖^2 = ⟪(sectionMetric hK).Q x,u⟫_ℝ + ⟪(sectionMetric hD).Q x,w⟫_ℝ := by
    rw [(sectionMetric hK).adj,(sectionMetric hD).adj,← inner_add_right,← hj,
      ← (sectionMetric hT).adj]
    exact (real_inner_self_eq_norm_sq v).symm
  have h₁ := sq_nonneg ‖(sectionMetric hK).Q x - u‖
  have h₂ := sq_nonneg ‖(sectionMetric hD).Q x - w‖
  rw [norm_sub_sq_real] at h₁ h₂
  change ‖v‖^2 ≤ ‖(sectionMetric hK).Q x‖^2 + ‖(sectionMetric hD).Q x‖^2
  linarith only [h₁,h₂,hh,hs]

theorem residual_sq (x : FourierSpace m) :
    ‖residual hK x‖^2 = ‖x‖^2 - ‖(sectionMetric hK).Q x‖^2 := by
  change ‖x-(sectionMetric hK).J ((sectionMetric hK).Q x)‖^2 = _
  rw [norm_sub_sq_real,← (sectionMetric hK).adj,(sectionMetric hK).norm_ext,
    real_inner_self_eq_norm_sq]
  ring

theorem residual_split (x : FourierSpace m) :
    ‖residual hK x‖^2 ≤ ‖residual hT x‖^2 + ‖(sectionMetric (hT.diff hK)).Q x‖^2 := by
  rw [residual_sq,residual_sq]
  linarith only [layer_projection hK hT x]

end DrumProof.Grid.Frequency
