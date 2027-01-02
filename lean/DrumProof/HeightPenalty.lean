-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.BallConditions
public import DrumProof.AxialSections
public import DrumProof.SectionForm
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter

set_option autoImplicit false

/-- Integrate the middle-band square over the transverse set at each height. -/
theorem height_penalty {d : ℕ} {F : Set (E d)} {e : E d} {u : E d → ℝ}
    (hd : 1 ≤ d) (f : Frame e) (he : ‖e‖ = 1) (hu : u ∈ testFunctions F)
    (γ : ℝ) {B : Set (E (d-1))} (hb : MeasurableSet B) :
    Integrable (fun t => penaltyMass γ B (sectionFn f u t)) := by
  let g := fun z : ℝ × E (d-1) => portion (ringCylinder e (√2)) u (f.point z) ^ 2
  have hi : Integrable g (volume.prod volume) :=
    (f.measure_preserving he).integrable_comp_of_integrable
      (portion_energy hu (ring_meas e (√2))).1
  simp_rw [penaltyMass,← middle_axis hd f he hu,← integral_indicator hb]
  exact (hi.indicator (measurable_snd hb)).integral_prod_left.const_mul γ

/-- The middle-band penalty on any transverse set is bounded by the full mass. -/
theorem height_penalty_le {m : ℕ} {S : Set (E m)} {v : E m → ℝ} {γ : ℝ}
    (hv : v ∈ testFunctions S) (hg : 0 ≤ γ) (B : Set (E m)) :
    penaltyMass γ B v ≤ γ * mass v := by
  obtain ⟨hi,hp⟩ := portion_energy hv (middle_meas m)
  obtain ⟨ha,hm⟩ := amplitude_mass hv
  apply mul_le_mul_of_nonneg_left _ hg
  exact (setIntegral_le_integral hi (Eventually.of_forall fun _ => sq_nonneg _)).trans
    (hp.trans ((setIntegral_le_integral ha.norm.integrable_sq
      (Eventually.of_forall fun _ => sq_nonneg _)).trans_eq hm))

end DrumProof.Grid.Frequency
