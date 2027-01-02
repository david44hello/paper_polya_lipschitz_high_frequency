-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.MaskedSpeedProof
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Mask
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

variable {d : ℕ}

theorem masked_comparison (hd : 2 ≤ d) : MaskedComparison d := by
  let _ : NeZero (d-1) := ⟨by omega⟩
  exact masked_of_speed (masked_speed hd)

theorem short_bound (hd : 2 ≤ d) : ShortBound d := short_of_masked (masked_comparison hd)

theorem directional_of_long (hd : 2 ≤ d) (hl : LongBound d) : Potential d ∧ Directional d :=
  directional_from_rows hd hl (short_bound hd)

/-- The short-interval estimate B6.1 on all finite-dimensional smooth
negative trial spaces. The potential support can be any measurable set. -/
theorem proposition_B6_1 (hd : 2 ≤ d) :
    ∃ b H₀ : ℝ, 0 < b ∧ ∀ H : ℝ, H₀ ≤ H → ∃ α₀ : ℝ, 0 < α₀ ∧
    ∀ α : ℝ, 0 < α → α ≤ α₀ → ∃ B : ℝ, 0 < B ∧
      ∀ M : ℝ, 0 < M → ∃ D : ℝ, 0 ≤ D ∧ ∀ F : Set (E d), IsOpen F →
        Bornology.IsBounded F → ∀ e : E d, ‖e‖ = 1 → ∀ f : Frame e,
        ∀ I, Activation F f H α I →
        ∀ A : Set (E d), MeasurableSet A → ∀ V, Negative F A M V →
          b * duration I - B * transverse F e 1 - D * vol (A ∩ F) ≤ Gap F V := by
  obtain ⟨b,H₀,hb,h⟩ := masked_comparison hd
  refine ⟨b,H₀,hb,?_⟩
  intro H hH
  obtain ⟨α₀,hα₀,hα⟩ := h H hH
  refine ⟨α₀,hα₀,?_⟩
  intro α ha ha'
  obtain ⟨B,hB,hM⟩ := hα α ha ha'
  refine ⟨B,hB,?_⟩
  intro M hm
  obtain ⟨D,hD,hF⟩ := hM M hm
  refine ⟨D,hD,?_⟩
  intro F ho hf e he f I hi A hA V hv
  have ht : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hl := ((ht.const_add (vol (A ∩ F))).const_mul D).const_sub
    (b * duration I - B * transverse F e 1)
  rw [add_zero] at hl
  refine le_of_tendsto hl ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  obtain ⟨Z,hz,hvol,hn⟩ := approximate_support ho hf hA hm hv (show 0 < δ from hδ)
  exact le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left hvol hD) _)
    (hF F ho hf e he f I hi Z hz V hn)

end DrumProof.Grid.Mask
