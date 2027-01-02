-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.ProjectionGlue
public import DrumProof.SlicePacket
public import DrumProof.SliceEnds
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Mask
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

open Frequency

namespace PhysicalSlice

variable {d : ℕ} [NeZero (d-1)] {F : Set (E d)} {e : E d} {f : Frame e}
    {I : Index d → Set ℝ} {H α ε q r γ l z s x y p p' : ℝ}
    {V : Submodule ℝ (E d → ℝ)}
    (a : Prototype d α H γ ε q r)
    (w : PhysicalSlice F f I H α l z x p V) (b : PhysicalSlice F f I H α z s y p' V)
    (hi : Activation F f H α I) (hx : x ∈ Ioo l z) (hy : y ∈ Ioo z s)
    (hc : ∀ t ∈ Ioo l z, ∀ i, x ∈ I i ↔ t ∈ I i)
    (hd : ∀ t ∈ Ioo z s, ∀ i, y ∈ I i ↔ t ∈ I i)

abbrev physical := (a.list w.b).physical
  (enlarged_open (f := f) (H := H) (t := x) w.b.openSet).measurableSet

include hi hx hy hc hd

theorem same_packet (i : Fin w.k) (j : Fin b.k)
    (h : w.b.cell i = b.b.cell j) (hz : z ∈ I (w.b.cell i)) :
    (physical a w).R (EuclideanSpace.basisFun _ ℝ i) =
      (physical a b).R (EuclideanSpace.basisFun _ ℝ j) := by
  have hl := (w.on_cut hi hx hc i (Or.inr rfl : z = l ∨ z = z)).1.mp hz
  have hr := (b.on_cut hi hy hd j (Or.inl rfl : z = z ∨ z = s)).1.mp (h ▸ hz)
  have hl₁ : w.b.l i ∉ I (w.b.cell i) := fun ht => (w.b.left i).not_gt (hi.subset _ ht)
  have hl₂ : w.b.r i ∉ I (w.b.cell i) := fun ht => (w.b.right i).not_gt (hi.subset _ ht)
  have hr₁ : b.b.l j ∉ I (b.b.cell j) := fun ht => (b.b.left j).not_gt (hi.subset _ ht)
  have hr₂ : b.b.r j ∉ I (b.b.cell j) := fun ht => (b.b.right j).not_gt (hi.subset _ ht)
  have hw := (w.endpoints i).2.2
  rw [h] at hw hl₁ hl₂
  obtain ⟨h₁,h₂⟩ := common_ends hi hw (b.endpoints j).2.2 hl₁ hl₂ hr₁ hr₂ hl hr
  exact prototype_same a w.b b.b _ _ i j h h₁ h₂

theorem projection_match {u : RealSpace (d-1)} (hu : Supported u (sectionAt F f z)) :
    (physical a w).ambientProjection (fourierEmbedding (d-1) u) =
      (physical a b).ambientProjection (fourierEmbedding (d-1) u) := by
  apply Packets.projection_glue _ _ (EuclideanSpace.basisFun _ ℝ) (EuclideanSpace.basisFun _ ℝ)
    w.b.cell b.b.cell w.b.distinct b.b.distinct {i | z ∈ I i}
    (fun _ ht => w.cut_present hi hx hc (Or.inr rfl) ht)
    (fun _ ht => b.cut_present hi hy hd (Or.inl rfl) ht)
    (same_packet a w b hi hx hy hc hd)
  · intro i ht
    exact (a.list w.b).endpoint _ i ((w.on_cut hi hx hc i (Or.inr rfl)).2 ht) hu
  intro i ht
  exact (a.list b.b).endpoint _ i ((b.on_cut hi hy hd i (Or.inl rfl)).2 ht) hu

/-- The two assembled compressed forms agree on the actual trace of
each pair of trials at the common cut. -/
theorem metric_match (hv : V ≤ testFunctions F) (u v : V) :
    ⟪(physical a w).metric ε (w.R u), w.R v⟫_ℝ =
      ⟪(physical a b).metric ε (b.L u), b.L v⟫_ℝ := by
  have he (t : V) : (w.R t).val = (b.L t).val :=
    Lp.ext ((w.rightTrace t).symm.trans (b.leftTrace t))
  have hj (t : V) : (physical a w).J (w.R t) = (physical a b).J (b.L t) :=
    congrArg (fourierEmbedding (d-1)) (he t)
  have hp (t : V) : (physical a w).ambientProjection ((physical a w).J (w.R t)) =
      (physical a b).ambientProjection ((physical a b).J (b.L t)) := by
    rw [hj]
    exact projection_match a w b hi hx hy hc hd (trace_support (hv t.property) (b.leftTrace t))
  have ht : (physical a w).T = (physical a b).T := by
    change (root (d-1)).comp (root (d-1)) = (root (d-1)).comp (root (d-1))
    rfl
  exact Packets.at_cut (physical a w) (physical a b) ε ht
    (w.R u) (w.R v) (b.L u) (b.L v) (hj u) (hj v) (hp u) (hp v)

end PhysicalSlice

end DrumProof.Grid.Mask
