-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.GeomVertical
public import DrumProof.GeomTangent
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency.Geom
open Set Metric
open scoped InnerProductSpace symmDiff

set_option autoImplicit false

/-- The central section of the enlargement tests regularity in the original slice. -/
theorem section_regular {d : ℕ} {e p : E d} (he : ‖e‖ = 1) (f : Frame e)
    {U : Set (E d)} {v : E (d-1)} (hv : ‖v‖ = 1) {k R a : ℝ} (hk : 0 < k)
    (h : vol (ball (0 : E (d-1)) R ∩ (sectionAt (enlarged U p k) f 0 ∆ Rough.halfspace 0 v)) < a) :
    chart f he p ∉ failures U f R a k := by
  have hs : sectionAt (enlarged U p k) f 0 =
      enlarged (sectionAt U f (chart f he p).1) (chart f he p).2 k := by
    ext y
    have hp := chart_point f he p
    unfold Frame.point at hp
    simp only [sectionAt,enlarged,mem_ofPred_eq,Frame.point,zero_smul,zero_add,
      map_add,map_smul,← add_assoc,hp]
  rw [hs] at h
  intro hfail
  exact hfail (from_error hv hk h)

/-- A change of height can change the halfspace test only in the transverse strip. -/
theorem halfspace_slice {d : ℕ} {e n : E d} (he : ‖e‖ = 1) (f : Frame e)
    (hn : ‖n‖ = 1) {v : E (d-1)} (hv : 0 < ‖v‖)
    (h : ∀ y, ⟪f.trans y,n⟫_ℝ = ⟪y,v⟫_ℝ) {t s : ℝ} (ht : |t| ≤ s) :
    sectionAt (Rough.halfspace 0 n) f t ∆ Rough.halfspace 0 (‖v‖⁻¹ • v) ⊆
      {y | |⟪y,v⟫_ℝ| ≤ s} := by
  have hb : |⟪t • e,n⟫_ℝ| ≤ s := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    simpa only [norm_smul,Real.norm_eq_abs,he,hn,mul_one] using ht
  obtain ⟨hl,hu⟩ := abs_le.mp hb
  intro y hy
  simp only [mem_symmDiff,sectionAt,Rough.halfspace,mem_ofPred_eq,sub_zero,Frame.point,
    inner_add_left,h,real_inner_smul_right,inv_mul_lt_iff₀ hv,mul_zero,not_lt] at hy
  change |⟪y,v⟫_ℝ| ≤ s
  rcases hy with ⟨ha,hy⟩ | ⟨hy,ha⟩
  · rw [abs_of_nonneg hy]
    linarith only [ha,hl]
  · rw [abs_of_neg hy]
    linarith only [ha,hu]

end DrumProof.Grid.Frequency.Geom
