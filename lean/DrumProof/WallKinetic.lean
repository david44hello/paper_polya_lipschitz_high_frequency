-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.WallTraceMap
public import DrumProof.SectionFatou
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Module Barrier Filter
open scoped ENNReal InnerProductSpace Topology FourierTransform

variable {m : ℕ} {D : Set (E m)} {hD : MeasurableSet D} {σ : Measure (E m)}
    (w : WallSpectrum hD σ)

/-- Lower semicontinuity controls the kinetic term of every form vector.
The surface norm passes to the limit by continuity of the trace. -/
theorem wall_fourier_energy (hf : volume D ≠ ⊤) (T : WallTrace w) (z : w.space) :
    Integrable (fun ξ => kin ξ * ‖𝓕 (toC (w.J z).val) ξ‖^2) ∧
      (∫ ξ, kin ξ * ‖𝓕 (toC (w.J z).val) ξ‖^2) ≤
        ‖z‖^2 - ‖w.J z‖^2 - ‖T.map z‖^2 := by
  obtain ⟨x,hx⟩ := smooth_approximation w z
  have hv := (w.J.continuous.tendsto z).comp hx
  have ht := (T.map.continuous.tendsto z).comp hx
  have ha := ((hx.norm.pow 2).sub (hv.norm.pow 2)).sub (ht.norm.pow 2)
  have he (i) : w.J (w.i (x i)) = (x i).val := w.agree _
  refine section_fatou hf hv ha ?_ ?_
  · intro i
    dsimp only [Function.comp_apply]
    rw [he]
    exact (smooth_fourier_energy w T (x i)).1
  intro i
  dsimp only [Function.comp_apply]
  conv_lhs => rw [he]
  exact (smooth_fourier_energy w T (x i)).2.le

theorem wall_mode_energy (hf : volume D ≠ ⊤) (T : WallTrace w) (k : Fin w.modes.N) :
    Integrable (fun ξ => kin ξ * ‖𝓕 (toC (w.e k).val) ξ‖^2) ∧
      (∫ ξ, kin ξ * ‖𝓕 (toC (w.e k).val) ξ‖^2) + ‖T.map (w.modes.z k)‖^2 ≤
        w.modes.v k := by
  obtain ⟨hi,he⟩ := wall_fourier_energy w hf T (w.modes.z k)
  rw [w.modes.norm_sq,w.modes.ortho.norm_eq_one,one_pow] at he
  refine ⟨hi,?_⟩
  unfold CoreSpectrum.e
  linarith only [he]

end DrumProof.Grid.Frequency
