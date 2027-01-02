-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.BallConditions
public import DrumProof.PhysicalSlice
public import DrumProof.PacketCut
import Mathlib.Tactic

set_option autoImplicit false

@[expose] public noncomputable section
namespace DrumProof.Grid.Mask
open Set MeasureTheory Frequency

/-- A cell with unchanged activation endpoints gives the same physical packet
in either list, independently of the comparison section. -/
theorem prototype_same {d : ℕ} [NeZero (d-1)] {F : Set (E d)} {e : E d} {f : Frame e}
    {α H γ ε q r : ℝ} {k n : ℕ} {S T : Set (E (d-1))} (a : Prototype d α H γ ε q r)
    (b : ActiveCells F f (Fin k) H α) (c : ActiveCells F f (Fin n) H α)
    (hS : MeasurableSet S) (hT : MeasurableSet T) (i : Fin k) (j : Fin n)
    (hc : b.cell i = c.cell j) (hl : b.l i = c.l j) (hr : b.r i = c.r j) :
    ((a.list b).physical hS).R (EuclideanSpace.basisFun (Fin k) ℝ i) =
      ((a.list c).physical hT).R (EuclideanSpace.basisFun (Fin n) ℝ j) := by
  change fourierEmbedding (d-1) ((a.list b).iso _) =
    fourierEmbedding (d-1) ((a.list c).iso _)
  rw [(a.list b).iso_basis, (a.list c).iso_basis]
  let packetAt (z : Index d) (l r : ℝ) :=
    masked (ends_measurable b.openSet f H z l r) (a.seed.atCell z a.fits).v
  apply congrArg (fourierEmbedding (d-1))
  change packetAt (b.cell i) (b.l i) (b.r i) = packetAt (c.cell j) (c.l j) (c.r j)
  rw [hc, hl, hr]

theorem trace_support {d : ℕ} {F : Set (E d)} {e : E d} {f : Frame e}
    {t : ℝ} {v : E d → ℝ} {w : Frequency.RealSpace (d-1)}
    (hv : v ∈ testFunctions F) (hw : (fun y => v (f.point (t,y))) =ᵐ[volume] w) :
    Supported w (sectionAt F f t) := by
  filter_upwards [hw] with y hy
  intro hn
  rw [← hy]
  by_contra h
  exact hn (hv.2.2 (subset_tsupport v (Function.mem_support.mpr h)))

end DrumProof.Grid.Mask
