-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.GridIntegral
public import Mathlib.MeasureTheory.Measure.ContinuousPreimage
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof
open MeasureTheory Set Filter
open scoped symmDiff ENNReal InnerProductSpace Topology

namespace Grid

variable {d : ℕ} {U : Set (E d)} {e : E d} {H α : ℝ} {f : Frame e}

theorem change_neg (U : Set (E d)) (p : E d) : change U (-p) = change U p := by
  have h := vol_shift_diff U (shift U (-p)) p
  rw [← shift_add, add_neg_cancel, show shift U 0 = U by simp [shift],
    symmDiff_comm] at h
  exact h.symm

theorem change_loss (hU : Drum U) (e : E d) (t : ℝ) :
    change U (t • e) = 2 * vol (U \ shift U (t • e)) := by
  have hm : MeasurableSet (shift U (t • e)) := by
    rw [shift_preimage]
    exact hU.1.measurableSet.preimage (measurable_id.add measurable_const)
  have he : vol (U \ shift U (t • e)) + overlap U e t = vol U :=
    measureReal_sdiff_add_inter hm hU.2.2
  rw [change_eq_overlap hU]
  linarith

theorem preimage_advance (U : Set (E d)) (f : Frame e) (t : ℝ) :
    f.point ⁻¹' (shift U (t • e)) = advance t (f.point ⁻¹' U) := by
  ext ⟨x,y⟩
  simp [advance,f.translate]

theorem advance_volume (t : ℝ) {A : Set (ProductSpace d)} (ha : MeasurableSet A) :
    volume (advance t A) = volume A := by
  exact ((measurePreserving_sub_right volume t).prod
    (measurePreserving_sub_right volume (0 : E (d-1)))).measure_preimage ha.nullMeasurableSet

theorem loss_cover (U : Set (E d)) (f : Frame e) (H α t : ℝ) :
    f.point ⁻¹' (U \ shift U (t • e)) ⊆
      (marked U f H α \ advance t (marked U f H α)) ∪
      (errorSet U f H α ∪ advance t (errorSet U f H α)) := by
  rw [preimage_sdiff,preimage_advance]
  rintro x ⟨hx,hn⟩
  by_cases h : x ∈ marked U f H α
  · by_cases ht : x ∈ advance t (marked U f H α)
    · exact .inr (.inr (.inr ⟨ht,hn⟩))
    exact .inl ⟨h,ht⟩
  exact .inr (.inl (.inl ⟨hx,h⟩))

theorem grid_loss (hU : Drum U) (hb : Bornology.IsBounded U) (he : ‖e‖ = 1)
    (hH : 0 < H) (ha : 0 < α) (ha' : α ≤ 1/2) (hg : regular U f H α)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    vol (U \ shift U (t • e)) ≤ massLong U f H α + massShort U f H α +
       2 * (errorConst d H α * transverse U e 1) := by
  have h₁ := missed_volume hb he hH ha ht hg
  have h₂ := error_bound hU he f hH ha ha'
  have hm : MeasurableSet (shift U (t • e)) := by
    rw [shift_preimage]
    exact hU.1.measurableSet.preimage (measurable_id.add measurable_const)
  have hx := (measure_mono (μ := volume) (loss_cover U f H α t)).trans
    ((measure_union_le _ _).trans (add_le_add h₁ (measure_union_le _ _)))
  rw [(f.measure_preserving he).measure_preimage
    (hU.1.measurableSet.diff hm).nullMeasurableSet, advance_volume _ (error_measurable hU.1 hH ha f)] at hx
  have hnn : 0 ≤ massLong U f H α + massShort U f H α :=
    add_nonneg (by unfold massLong; positivity) (mul_nonneg (by positivity)
      (tsum_nonneg fun _ => measureReal_nonneg))
  have hne : 0 ≤ errorConst d H α * transverse U e 1 := by
    have h₃ := vol_nonneg (shifts (d-1) H)
    have h₄ := transverse_nn hU.2.2 e
    unfold errorConst
    positivity
  have hupper := hx.trans (add_le_add (le_refl _) (add_le_add h₂ h₂))
  rw [← ENNReal.ofReal_add hne hne,← ENNReal.ofReal_add hnn (add_nonneg hne hne),
    ← two_mul] at hupper
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hupper).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- The axial inequality in the grid estimate of Section B5. -/
theorem grid_geometry (hU : Drum U) (hb : Bornology.IsBounded U) (he : ‖e‖ = 1)
    (hH : 0 < H) (ha : 0 < α) (ha' : α ≤ 1/2) (hg : regular U f H α) :
    axial U e 1 ≤ 2 * massLong U f H α + 2 * massShort U f H α +
      4 * errorConst d H α * transverse U e 1 := by
  refine csSup_le ⟨_,0,by simp,rfl⟩ ?_
  rintro _ ⟨t,ht,rfl⟩
  have heq : change U (t • e) = change U (|t| • e) := by
    rcases le_total 0 t with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h,neg_smul,change_neg]
  rw [heq, change_loss hU]
  linarith only [grid_loss hU hb he hH ha ha' hg ⟨abs_nonneg t,ht⟩]

end Grid
end DrumProof
