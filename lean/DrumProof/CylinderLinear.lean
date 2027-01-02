-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.AxialBands
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real
open scoped ENNReal FourierTransform

set_option autoImplicit false

variable {d : ℕ} {e : E d} {S : Set (E d)} {u : E d → ℝ} {J : ℝ}

theorem trial_linear {H : Type} [AddCommGroup H] [Module ℝ H]
    (u : H →ₗ[ℝ] (E d → ℝ)) (hu : ∀ v, u v ∈ testFunctions S) :
    ∃ g : H →ₗ[ℝ] (E d → ℂ), ∀ v, g v = amplitude (u v) := by
  have hm (v : H) : MemLp (u v) 2 :=
    (hu v).1.continuous.memLp_of_hasCompactSupport (hu v).2.1
  let T := realize u hm
  have he (v : H) : ⇑(T v) =ᵐ[volume] u v := (hm v).coeFn_toLp
  have hi (v : H) : Integrable (T v) :=
    ((hu v).1.continuous.integrable_of_hasCompactSupport (hu v).2.1).congr (he v).symm
  refine ⟨transform T hi, fun v => ?_⟩
  have hc : toC (T v) =ᵐ[volume] toC (u v) := (he v).fun_comp Complex.ofReal
  change amplitude (T v) = amplitude (u v)
  funext ξ
  rw [amplitude, amplitude, Real.fourier_congr_ae hc]

theorem portion_map {H : Type} [AddCommGroup H] [Module ℝ H]
    (u : H →ₗ[ℝ] (E d → ℝ)) (hu : ∀ v, u v ∈ testFunctions S)
    {σ : Measure (E d)} (hs : σ ≤ volume) {A : Set (E d)} (ha : MeasurableSet A) :
    ∃ R : H →ₗ[ℝ] Lp ℝ 2 σ, ∀ v, (⇑(R v) =ᵐ[σ] portion A (u v)) ∧
      ‖R v‖^2 = ∫ t, (portion A (u v) t)^2 ∂σ := by
  obtain ⟨g, hg⟩ := trial_linear u hu
  have hi (v : H) : Integrable (A.indicator (amplitude (u v))) :=
    (amplitude_integrable (hu v)).indicator ha
  let P : H →ₗ[ℝ] (E d → ℝ) :=
    { toFun := fun v => portion A (u v)
      map_add' := by
        intro v w
        unfold portion
        rw [← hg (v+w), map_add, hg v, hg w, Set.indicator_add', inverse_add (hi v) (hi w)]
      map_smul' := by
        intro c v
        have he : A.indicator (c • g v) = c • A.indicator (g v) := by
          funext ξ
          by_cases hx : ξ ∈ A <;> simp [hx]
        unfold portion
        rw [← hg (c • v), map_smul, he, hg v]
        funext y
        simp only [inverse_formula, Real.fourier_eq, Pi.smul_apply, RingHom.id_apply]
        simp_rw [smul_comm _ c, integral_smul, mul_smul_comm, Complex.smul_re] }
  have hm (v : H) : MemLp (P v) 2 σ := by
    apply MemLp.mono_measure hs
    have hc : Continuous (P v) := inverse_continuous (hi v)
    exact (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr (portion_energy (hu v) ha).1
  refine ⟨realize P hm, fun v => ⟨(hm v).coeFn_toLp, ?_⟩⟩
  rw [realized_norm]
  simp only [Real.norm_eq_abs, sq_abs]
  rfl

end DrumProof.Grid.Frequency
