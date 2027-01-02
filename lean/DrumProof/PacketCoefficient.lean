-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.BallConditions
public import DrumProof.SectionEnergies
public import DrumProof.PhysicalSlice
public import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic

set_option autoImplicit false

@[expose] public noncomputable section
namespace DrumProof.Grid.Mask
open Set MeasureTheory Filter Frequency
open scoped InnerProductSpace

variable {d : ℕ} {e : E d} {S : Set (E d)} {u : E d → ℝ}

/-- The coefficient of a transverse section against a fixed wave. -/
def coefficient (f : Frame e) (w : Wave (d-1)) (u : E d → ℝ) (t : ℝ) :=
  ∫ y, w y * sectionFn f u t y

theorem coeff_deriv (f : Frame e) (w : Wave (d-1)) (hw : Integrable w)
    (hu : u ∈ testFunctions S) (t : ℝ) :
    HasDerivAt (coefficient f w u) (coefficient f w (along e u) t) t := by
  have ha := along_test e hu
  obtain ⟨C,hC⟩ := ha.2.1.exists_bound_of_continuous ha.1.continuous
  let F (s : ℝ) (y : E (d-1)) := w y * sectionFn f u s y
  let G (s : ℝ) (y : E (d-1)) := w y * sectionFn f (along e u) s y
  have hi {a : E d → ℝ} (h : a ∈ testFunctions S) (s : ℝ) :
      Integrable (fun y => w y * sectionFn f a s y) := by
    have ht := section_test_fn f h s
    exact (Lp.memLp w).integrable_mul
      (ht.1.continuous.memLp_of_hasCompactSupport (p := 2) ht.2.1)
  have hb (y : E (d-1)) (s : ℝ) : ‖G s y‖ ≤ ‖w y‖ * C := by
    unfold G
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC (f.point (s,y))) (norm_nonneg _)
  have hd (y : E (d-1)) (s : ℝ) : HasDerivAt (fun a => F a y) (G s y) s :=
    (along_deriv f hu s y).const_mul (w y)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    (bound := fun y => ‖w y‖ * C) (x₀ := t) (s := univ) (μ := volume) univ_mem
    (Eventually.of_forall fun s => (hi hu s).aestronglyMeasurable) (hi hu t)
    (hi ha t).aestronglyMeasurable (Eventually.of_forall fun y s _ => hb y s)
    (hw.norm.mul_const C) (Eventually.of_forall fun y s _ => hd y s)).2

theorem coeff_continuous (f : Frame e) (w : Wave (d-1)) (hw : Integrable w)
    (hu : u ∈ testFunctions S) : Continuous (coefficient f w u) :=
  continuous_iff_continuousAt.mpr fun t => (coeff_deriv f w hw hu t).continuousAt

theorem coeff_inner (f : Frame e) (w : Wave (d-1)) (t : ℝ) {v : Wave (d-1)}
    (hv : sectionFn f u t =ᵐ[volume] v) : coefficient f w u t = ⟪w,v⟫_ℝ := by
  rw [coefficient, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hv] with y hy
  rw [hy, Real.inner_apply, mul_comm]

end DrumProof.Grid.Mask
