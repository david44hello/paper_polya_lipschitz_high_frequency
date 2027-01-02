-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.BallConditions
public import DrumProof.AxialSections
public import DrumProof.SliceVolume
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real
open scoped ContDiff InnerProductSpace FourierTransform

set_option autoImplicit false

variable {d : ℕ} {S : Set (E d)} {u : E d → ℝ} {e : E d}

theorem section_test_fn (f : Frame e) (hu : u ∈ testFunctions S) (t : ℝ) :
    sectionFn f u t ∈ testFunctions (sectionAt S f t) := by
  let g : E (d-1) → E d := fun y => f.point (t,y)
  have hg : ContDiff ℝ ∞ g := by
    change ContDiff ℝ ∞ (fun y => t • e + f.trans y)
    exact contDiff_const.add f.trans.contDiff
  have hi : Isometry g := by
    apply Isometry.of_dist_eq
    intro x y
    simp only [g, Frame.point, dist_add_left, f.trans.isometry.dist_eq]
  exact ⟨hu.1.comp hg, hu.2.1.comp_isClosedEmbedding hi.isClosedEmbedding,
    fun _ hy => hu.2.2 (tsupport_comp_subset_preimage u hg.continuous hy)⟩

private theorem section_point_embedding (f : Frame e) (he : ‖e‖ = 1) :
    Topology.IsClosedEmbedding f.point :=
  (f.join he).isometry.isClosedEmbedding.comp
    (WithLp.homeomorphProd 2 ℝ (E (d-1))).symm.isClosedEmbedding

/-- The transverse projection of the support works for every frequency and height. -/
theorem section_amplitude_continuous (f : Frame e) (he : ‖e‖ = 1) (hu : u ∈ testFunctions S) :
    Continuous (fun z : E (d-1) × ℝ => amplitude (sectionFn f u z.2) z.1) := by
  let G := fun (z : E (d-1) × ℝ) (y : E (d-1)) =>
    Complex.exp (↑(-2 * π * ⟪y, (2*π)⁻¹ • z.1⟫_ℝ) * Complex.I) • (u (f.point (z.2,y)) : ℂ)
  have hc : Continuous (Function.uncurry G) := by
    have h := hu.1.continuous.comp f.continuous_point
    have hphase : Continuous (fun p : (E (d-1) × ℝ) × E (d-1) =>
        Complex.exp (↑(-2 * π * ⟪p.2, (2*π)⁻¹ • p.1.1⟫_ℝ) * Complex.I)) := by
      fun_prop
    exact hphase.smul
      (Complex.continuous_ofReal.comp (h.comp (continuous_fst.snd.prodMk continuous_snd)))
  have hk := hu.2.1.comp_isClosedEmbedding (section_point_embedding f he)
  simp_rw [amplitude, Real.fourier_eq']
  apply continuous_const.mul
  rw [← continuousOn_univ]
  refine continuousOn_integral_of_compact_support (f := G)
    (hk.isCompact.image continuous_snd) hc.continuousOn ?_
  intro z y _ hy
  have hz : u (f.point (z.2,y)) = 0 := by
    by_contra hn
    exact hy ⟨(z.2,y), subset_closure (show (z.2,y) ∈ Function.support (u ∘ f.point) from hn), rfl⟩
  simp [G,hz]

theorem section_mass (f : Frame e) (he : ‖e‖ = 1) (hu : u ∈ testFunctions S) :
    Integrable (fun t => mass (sectionFn f u t)) ∧
      (∫ t, mass (sectionFn f u t)) = mass u := by
  let F := fun x => u x ^ 2
  have hi : Integrable (F ∘ f.point) (volume.prod volume) :=
    (f.measure_preserving he).integrable_comp_of_integrable (test_sq_integrable hu)
  refine ⟨hi.integral_prod_left, ?_⟩
  exact (integral_prod (F ∘ f.point) hi).symm.trans
    ((f.measure_preserving he).integral_comp (section_point_embedding f he).measurableEmbedding F)

end DrumProof.Grid.Frequency
