-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.SlabTrial
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

open Barrier Phase.Channel Module

variable {d m : ℕ} {t η : ℝ} {F Z : Set (E d)} {e : E d}
    {V : Submodule ℝ (E d → ℝ)} {M τ l s : ℝ}

/-- Fixed data for one coarse slab. The transverse section K is enlarged
to D, with the spectral approximation required on D only. -/
structure WallSection (m : ℕ) (t η : ℝ) where
  K : Set (E m)
  D : Set (E m)
  σ : Measure (E m)
  [finite : IsFiniteMeasure σ]
  w : E m
  unit : ‖w‖ = 1
  edges : OuterBound w σ
  coreOpen : IsOpen K
  bounded : Bornology.IsBounded K
  meas : MeasurableSet D
  volFinite : volume D ≠ ⊤
  margin : thickening η K ⊆ D
  smallTube : volume (tube K 1) ≠ ⊤
  largeTube : volume (tube D 1) ≠ ⊤
  u : ℝ
  p : ℝ
  c : ℝ
  pCore : vol (tube K 1) ≤ p
  pWall : vol (tube D 1) ≤ p
  data : WallData meas coreOpen.measurableSet σ u p c t

attribute [instance] WallSection.finite

theorem WallSection.nonneg (w : WallSection m t η) : 0 ≤ w.p :=
  (vol_nonneg _).trans w.pCore

theorem WallSection.error_nonneg (w : WallSection m t η) : 0 ≤ w.c := by
  have h := w.data.density 0 (fun _ => 0) (by simp)
  simpa using h

def openingVolume (F : Set (E d)) (f : Frame e) (l s : ℝ) (w : WallSection (d-1) t η) :=
  ∫ x in Ioc l s, opened F f w.K w.σ x

theorem openingVolume_nonneg (F : Set (E d)) (f : Frame e) (l s : ℝ)
    (w : WallSection (d-1) t η) : 0 ≤ openingVolume F f l s w :=
  integral_nonneg fun _ => add_nonneg (vol_nonneg _) measureReal_nonneg

theorem cutoff_exists (ht : 0 < t) (hm : 0 < M) :
    ∃ J : ℝ, √2 ≤ J ∧ 3*M ≤ t^5*(J^2-1) := by
  let J := 3 + √(3*M/t^5+1)
  refine ⟨J,?_,?_⟩
  · unfold J
    linarith [sqrt_nonneg (3*M/t^5+1),show √(2:ℝ) ≤ 2 by norm_num]
  rw [← div_le_iff₀' (by positivity)]
  unfold J
  nlinarith only [sq_sqrt (show 0 ≤ 3*M/t^5+1 by positivity),sqrt_nonneg (3*M/t^5+1)]

end DrumProof.Grid.Frequency
