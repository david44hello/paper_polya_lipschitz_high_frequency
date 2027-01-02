-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.WallCutPair
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter
open scoped ENNReal InnerProductSpace

variable {m : ℕ} {D G : Set (E m)} {hD : MeasurableSet D}
    {σ : Measure (E m)} [IsFiniteMeasure σ] {θ : E m → ℝ} {L : ℝ}
    (hf : volume D ≠ ⊤) (hG : MeasurableSet G) (ht : θ ∈ testFunctions G)
    (ha : ∀ x, |θ x| ≤ 1) (hb : ∀ i x, |pd i θ x| ≤ L)

include hG ha in
private theorem core_local_mass (x : core hD) :
    let M := coreCut hD hf ht
    ⟪x.val,(M (M x)).val⟫_ℝ ≤ ‖mask hG x.val.val‖^2 := by
  intro M
  let u := (smoothCore hD hf x).val
  have hu : u ∈ testFunctions D := (smoothCore hD hf x).property
  have he : (θ*(θ*u)) =ᵐ[volume] (M (M x)).val.val := by
    have h := smoothCore_rep hD hf (M (M x))
    simpa only [M,coreCut_val] using h
  refine le_trans (le_of_eq ?_) ((cut_local_mass hG ht ha hu).trans_eq (smooth_mask_sq hf hG x))
  change ⟪x.val.val,(M (M x)).val.val⟫_ℝ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [he,smoothCore_rep hD hf x] with y hy hx
  change inner ℝ (x.val.val y) ((M (M x)).val.val y) = (θ*u) y ^ 2
  rw [Real.inner_apply,← hy,← hx]
  simp only [Pi.mul_apply,u]
  ring

include hG ha hb in
/-- The completed multiplier test uses no derivative of an eigenvector
representative. It takes place entirely in the form completion. -/
theorem wall_local_energy (w : WallSpectrum hD σ) (M : w.space →L[ℝ] w.space)
    (he : ∀ x, M (w.i x) = w.i (coreCut hD hf ht x)) (k : Fin w.modes.N) :
    ‖M (w.modes.z k)‖^2 ≤ (2 + m*L^2) * ‖mask hG (w.e k).val‖^2 := by
  let B := (mask hG).comp ((sectionSpace hD).subtypeL.comp w.J)
  have hp : ∀ z, ‖M z‖^2 ≤ ⟪z,M (M z)⟫_ℝ + m*L^2*‖B z‖^2 := by
    apply isClosed_property w.dense (isClosed_le (by fun_prop) (by fun_prop))
    intro x
    simp only [B,ContinuousLinearMap.comp_apply,he,w.agree]
    exact wall_cut_pair hf hG ht hb w x
  have hm : ∀ z, ⟪w.J z,w.J (M (M z))⟫_ℝ ≤ ‖B z‖^2 := by
    apply isClosed_property w.dense (isClosed_le (by fun_prop) (by fun_prop))
    intro x
    simp only [B,ContinuousLinearMap.comp_apply,he,w.agree]
    exact core_local_mass hf hG ht ha x
  have h := hp (w.modes.z k)
  rw [w.modes.weak] at h
  change _ ≤ (2 + m*L^2) * ‖B (w.modes.z k)‖^2
  have hv := w.modes.pos k
  have hv' := w.modes.lt k
  have h₁ := mul_le_mul_of_nonneg_left (hm (w.modes.z k)) (show 0 ≤ 1 + w.modes.v k by linarith)
  have h₂ := mul_le_mul_of_nonneg_right (show 1 + w.modes.v k ≤ 2 by linarith)
    (sq_nonneg ‖B (w.modes.z k)‖)
  linarith only [h,h₁,h₂]

end DrumProof.Grid.Frequency
