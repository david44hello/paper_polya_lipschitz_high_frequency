-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.BallConditions
public import DrumProof.AxialSections
public import DrumProof.SectionRegular
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real

set_option autoImplicit false

def localMass {d : ℕ} (Z : Set (E d)) {e : E d} (f : Frame e) (u : E d → ℝ) (t : ℝ) :=
  ∫ y in sectionAt Z f t, low (sectionFn f u t) y ^ 2

theorem local_total {d : ℕ} {F Z : Set (E d)} {e : E d} {u : E d → ℝ}
    (hd : 1 ≤ d) (f : Frame e) (he : ‖e‖ = 1) (hz : BoxUnion Z) (hu : u ∈ testFunctions F) :
    Integrable (localMass Z f u) ∧
      (∫ t, localMass Z f u t) = ∫ y in Z, portion (belowCylinder e) u y ^ 2 := by
  let g := Z.indicator (fun y => portion (belowCylinder e) u y ^ 2)
  have hi : Integrable (g ∘ f.point) (volume.prod volume) :=
    (f.measure_preserving he).integrable_comp_of_integrable
      ((portion_energy hu (below_meas e)).1.indicator hz.isOpen.measurableSet)
  have hs : localMass Z f u = fun t => ∫ y, (g ∘ f.point) (t,y) := by
    funext t
    change _ = ∫ y, (sectionAt Z f t).indicator
      (fun y => portion (belowCylinder e) u (f.point (t,y)) ^ 2) y
    rw [integral_indicator (Slice.open_section hz.isOpen f t).measurableSet]
    simp_rw [low_axis hd f he hu]
    rfl
  have hf : Topology.IsClosedEmbedding f.point :=
    (f.join he).isometry.isClosedEmbedding.comp
      (WithLp.homeomorphProd 2 ℝ (E (d-1))).symm.isClosedEmbedding
  rw [hs]
  refine ⟨hi.integral_prod_left, ?_⟩
  exact (integral_prod (g ∘ f.point) hi).symm.trans
    (((f.measure_preserving he).integral_comp hf.measurableEmbedding g).trans
      (integral_indicator hz.isOpen.measurableSet))

theorem local_empty {d : ℕ} {F : Set (E d)} {e : E d} {u : E d → ℝ}
    (f : Frame e) (Z : Set (E d)) (hu : u ∈ testFunctions F) {t : ℝ}
    (ht : ¬(sectionAt F f t).Nonempty) : localMass Z f u t = 0 := by
  have h0 : sectionFn f u t = 0 := by
    funext y
    by_contra hy
    exact ht ⟨y, (section_test_fn f hu t).2.2
      (subset_closure (show y ∈ Function.support (sectionFn f u t) from hy))⟩
  simp [localMass, h0, low, evaluate, amplitude, Real.fourier_eq', toC]

end DrumProof.Grid.Frequency
