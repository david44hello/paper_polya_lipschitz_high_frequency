-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.PacketCoefficient
public import DrumProof.SliceMatching
public import DrumProof.SectionEnergies
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Mask.PhysicalSlice
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

open Frequency

variable {d : ℕ} {F : Set (E d)} {e : E d} {f : Frame e}
    {I : Index d → Set ℝ} {H α ε q r γ l z s x y p p' : ℝ}
    {V : Submodule ℝ (E d → ℝ)} {u : E d → ℝ}
    (a : Prototype d α H γ ε q r)
    (w : PhysicalSlice F f I H α l z x p V) (b : PhysicalSlice F f I H α z s y p' V)

def amp (u : E d → ℝ) (i : Fin w.k) := coefficient f ((a.list w.b).packet i) u

theorem amp_integrable (i : Fin w.k) : Integrable ((a.list w.b).packet i) := by
  let h := (a.list w.b).measurable i
  have hu := masked_support h ((a.list w.b).support i)
  exact supported_integrable (measure_ne_top_of_subset sdiff_subset (cube_finite _ _))
    _ hu

theorem amp_deriv (hu : u ∈ testFunctions F) (i : Fin w.k) (t : ℝ) :
    HasDerivAt (amp a w u i) (amp a w (along e u) i t) t :=
  coeff_deriv f _ (amp_integrable a w i) hu t

theorem amp_continuous (hu : u ∈ testFunctions F) (i : Fin w.k) :
    Continuous (amp a w u i) :=
  continuous_iff_continuousAt.mpr fun t => (amp_deriv a w hu i t).continuousAt

theorem amp_end (hu : u ∈ testFunctions F) (i : Fin w.k) {t : ℝ}
    (ht : t = w.b.l i ∨ t = w.b.r i) : amp a w u i t = 0 := by
  have hv := section_test_fn f hu t
  rw [amp,coeff_inner f _ t (testLp_ae hv).symm]
  exact (a.list w.b).packet_zero i ht (testLp_support hv)

theorem amp_empty (t : ℝ) (h : ¬(sectionAt F f t).Nonempty)
    (hu : u ∈ testFunctions F) (i : Fin w.k) : amp a w u i t = 0 := by
  have he (y : E (d-1)) : sectionFn f u t y = 0 := by
    by_contra hn
    exact h ⟨y,hu.2.2 (subset_tsupport u (Function.mem_support.mpr hn))⟩
  simp only [amp,coefficient,he,mul_zero,integral_zero]

def projectionMass (u : E d → ℝ) (t : ℝ) := ∑ i, amp a w u i t ^ 2

theorem projection_continuous (hu : u ∈ testFunctions F) :
    Continuous (projectionMass a w u) :=
  continuous_finsetSum _ fun i _ => (amp_continuous a w hu i).pow 2

theorem projection_coeff (t : ℝ)
    {v : sectionSpace (enlarged_open (f := f) (H := H) (t := x) w.b.openSet).measurableSet}
    (hv : sectionFn f u t =ᵐ[volume] v.val) :
    projectionMass a w u t = ‖(physical a w).coeff v‖^2 := by
  let P := physical a w
  have h (i : Fin w.k) : amp a w u i t = P.coeff v i := by
    rw [amp,coeff_inner f _ _ hv]
    have hp := P.packet_adj (EuclideanSpace.basisFun (Fin w.k) ℝ i) (P.J v)
    change ⟪fourierEmbedding (d-1) ((a.list w.b).iso _),
      fourierEmbedding (d-1) v.val⟫_ℝ =
      ⟪EuclideanSpace.basisFun (Fin w.k) ℝ i,P.coeff v⟫_ℝ at hp
    rw [(fourierEmbedding (d-1)).inner_map_map,(a.list w.b).iso_basis] at hp
    exact hp.trans (by simp [EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_left])
  rw [projectionMass,EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) (h i)

theorem amp_common (i : Fin w.k) (j : Fin b.k) (h : w.b.cell i = b.b.cell j)
    (hl : w.b.l i = b.b.l j) (hr : w.b.r i = b.b.r j) (u : E d → ℝ) :
    amp a w u i = amp a b u j := by
  have h₁ : (a.list w.b).packet i = (a.list b.b).packet j := by
    let packetAt (c : Index d) (l r : ℝ) :=
      masked (ends_measurable w.b.openSet f H c l r) (a.seed.atCell c a.fits).v
    change packetAt (w.b.cell i) (w.b.l i) (w.b.r i) =
      packetAt (b.b.cell j) (b.b.l j) (b.b.r j)
    rw [h,hl,hr]
  rw [amp,amp,h₁]

end DrumProof.Grid.Mask.PhysicalSlice
