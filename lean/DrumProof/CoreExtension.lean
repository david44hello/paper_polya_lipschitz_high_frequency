-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.CoreSpectrum
public import DrumProof.BandMaps
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Barrier.CoreSpectrum
open Real

variable {X H Y : Type} [AddCommGroup X] [Module ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {j : X →ₗ[ℝ] H} {A : X → ℝ} (w : CoreSpectrum j A)

/-- Extend a map bounded in the form norm from the dense image
of the smooth core to the whole form space. -/
theorem extension (P : X →ₗ[ℝ] Y) {C : ℝ} (hc : 0 ≤ C)
    (hn : ∀ x, ‖P x‖^2 ≤ C * A x) :
    ∃ M : w.space →L[ℝ] Y, ∀ x, M (w.i x) = P x := by
  have hb (x : X) : ‖P x‖ ≤ √C * ‖w.i x‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt hc,← w.norm]
    exact hn x
  exact ⟨P.extendOfNorm w.i,fun x => LinearMap.extendOfNorm_eq w.dense ⟨√C,hb⟩ x⟩

theorem extend_on_core (P : X →ₗ[ℝ] X) {C : ℝ} (hc : 0 ≤ C)
    (hn : ∀ x, A (P x) ≤ C * A x) :
    ∃ M : w.space →L[ℝ] w.space, ∀ x, M (w.i x) = w.i (P x) := by
  exact w.extension (w.i.comp P) hc (fun x => (w.norm (P x)).symm.trans_le (hn x))

open MeasureTheory Grid.Frequency

theorem extend_trace {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (P : X →ₗ[ℝ] Ω → ℝ) (hm : ∀ x, MemLp (P x) 2 μ)
    (hn : ∀ x, (∫ y, (P x y)^2 ∂μ) ≤ A x) :
    ∃ M : w.space →L[ℝ] Lp ℝ 2 μ, ∀ x, ‖M (w.i x)‖^2 = ∫ y, (P x y)^2 ∂μ := by
  have he (x : X) : ‖realize P hm x‖^2 = ∫ y, (P x y)^2 ∂μ := by
    simp only [realized_norm,Real.norm_eq_abs,sq_abs]
  obtain ⟨M,hM⟩ := w.extension (realize P hm) zero_le_one
    (fun x => by rw [one_mul,he]; exact hn x)
  exact ⟨M,fun x => by rw [hM,he]⟩

end DrumProof.Barrier.CoreSpectrum
