-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.PortionDerivative
public import DrumProof.OuterPortion
public import DrumProof.BarrierStrip
public import DrumProof.CylinderTransport
import Mathlib.Tactic

set_option autoImplicit false

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter

variable {m : ℕ} {e : E m} {S A : Set (E m)} {u : E m → ℝ}

private theorem portion_line_energy (f : Frame e) (he : ‖e‖ = 1)
    (hu : u ∈ testFunctions S) (ha : MeasurableSet A) :
    (∀ᵐ z : E (m-1), MemLp (fun t => portion A u (f.point (t,z))) 2) ∧
    Integrable (Barrier.lineSq (fun z t => portion A u (f.point (t,z)))) ∧
    (∫ z, Barrier.lineSq (fun z t => portion A u (f.point (t,z))) z) =
      ∫ x, portion A u x ^ 2 := by
  let g := fun x => portion A u x ^ 2
  have hi : Integrable (g ∘ orient f) (volume.prod volume) :=
    (orient_measure f he).integrable_comp_of_integrable (portion_energy hu ha).1
  refine ⟨?_,hi.integral_prod_left,(integral_prod (g ∘ orient f) hi).symm.trans
    ((orient_measure f he).integral_comp (orient_embed f he) g)⟩
  filter_upwards [hi.prod_right_ae] with z hz
  have hc : Continuous (fun t => portion A u (f.point (t,z))) :=
    (portion_continuous hu ha).comp (f.continuous_point.comp (continuous_id.prodMk continuous_const))
  exact (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr hz

/-- The trace of a frequency portion on separated points of the axial lines
is controlled by its mass and the mass of its axial derivative. -/
theorem portion_surface_bound (f : Frame e) (he : ‖e‖ = 1)
    (hu : u ∈ testFunctions S) (ha : MeasurableSet A) (a : E (m-1) → Finset ℝ)
    (hsep : ∀ᵐ z, ∀ i ∈ a z, ∀ j ∈ a z, i ≠ j → 1 ≤ |i - j|)
    (hm : AEStronglyMeasurable
      (Barrier.edgeMass a (fun z t => portion A u (f.point (t,z)))) volume) :
    (∫ z, Barrier.edgeMass a (fun z t => portion A u (f.point (t,z))) z) ≤
      (∫ x, portion A u x ^ 2) +
        2 * (√(∫ x, portion A u x ^ 2) * √(∫ x, portion A (along e u) x ^ 2)) := by
  let W := fun (z : E (m-1)) (t : ℝ) => portion A u (f.point (t,z))
  let D := fun (z : E (m-1)) (t : ℝ) => portion A (along e u) (f.point (t,z))
  have hd : Barrier.dx W = D := by
    funext z t
    exact (portion_deriv e hu ha t (f.trans z)).deriv
  have hc (z : E (m-1)) : ContDiff ℝ 1 (W z) := by
    refine contDiff_one_iff_deriv.mpr
      ⟨fun t => (portion_deriv e hu ha t (f.trans z)).differentiableAt,?_⟩
    change Continuous (Barrier.dx W z)
    rw [hd]
    exact (portion_continuous (along_test e hu) ha).comp
      (f.continuous_point.comp (continuous_id.prodMk continuous_const))
  obtain ⟨hw,hi,hw'⟩ := portion_line_energy f he hu ha
  obtain ⟨hg,hj,hg'⟩ := portion_line_energy f he (along_test e hu) ha
  have h := (Barrier.surface_bound a W hsep (Eventually.of_forall fun z _ _ =>
    (hc z).contDiffOn.absolutelyContinuousOnInterval) hw (by rw [hd]; exact hg)
    hi (by rw [hd]; exact hj) hm).2
  rwa [hd,hw',hg'] at h

end DrumProof.Grid.Frequency
