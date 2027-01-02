-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.LiftChord
public import DrumProof.SampleForms
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Mask.PhysicalSlice
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

open Phase Phase.Channel Frequency ProjectionLoss

variable {d : ℕ} [NeZero (d-1)] {F Z : Set (E d)} {e : E d} {f : Frame e}
    {I : Index d → Set ℝ} {H α ε q r γ l s x p M A ρ : ℝ}
    {V : Submodule ℝ (E d → ℝ)}
    (a : Prototype d α H γ ε q r) (g : Prototype.Rates d γ A)
    (w : PhysicalSlice F f I H α l s x p V) (J : ℝ)

variable (ν : Measure (E (d-1))) [IsFiniteMeasure ν]
    (b : (sample a g w J ν).u.Enlargement (sample a g w J ν).nodes (3*M) γ ρ)

def Lmap : V →ₗ[ℝ] b.data.U := w.leftIn b.contains
def Rmap : V →ₗ[ℝ] b.data.U := w.rightIn b.contains

def squaredTrace (z : b.data.U) :=
  ⟪repaired b.data.U (b.data.p.metric ε) b.data.ρ z,z⟫_ℝ

/-- Integrating the physical chord gives the affine action in the enlarged
section, including the exact averaged potential. -/
theorem lifted_integral (hl : l < s) (z : V) :
    (∫ t in Ioc l s, chordBase a w J z t - 3*M * lowSquare ν (pathValue f z.val l s t)) =
      intervalAction (b.data.kineticForm γ) b.data.potentialForm (s-l)
        (Lmap a g w J ν b z) (Rmap a g w J ν b z) := by
  let u := sample a g w J ν
  refine Eq.trans ?_ (integral_intervalAction (u.kinetic_quad b) (u.potential_quad b) hl
    (Lmap a g w J ν b z) (Rmap a g w J ν b z))
  exact integral_congr_ae (Eventually.of_forall fun t => (lifted_density a g w J ν b z t).symm)

private theorem passage_on {ε q r γ k : ℝ} {n : ℕ} (u : SectionData ε q r k n)
    (hc : u.Coordinates γ) (hp : 0 < u.ρ) (he : ε ≤ 1/8)
    (hg : 0 < γ) (hg' : γ ≤ 1/8) {h : ℝ} (hh : 0 < h)
    {X : Type} [AddCommGroup X] [Module ℝ X] (K : Submodule ℝ X)
    (L R : X →ₗ[ℝ] u.U) (E : X → ℝ)
    (hE : ∀ z, E z = intervalAction (u.kineticForm γ) u.potentialForm h (L z) (R z)) :
    Passage (fun z : K => ⟪repaired u.U (u.p.metric ε) u.ρ (L z.val),L z.val⟫_ℝ)
      (fun z : K => ⟪repaired u.U (u.p.metric ε) u.ρ (R z.val),R z.val⟫_ℝ)
      (fun z : K => E z.val) (h * u.phaseRate) := by
  simp_rw [hE]
  intro S B hS
  exact u.passage (V := ↥K) hc hp he hg hg' hh (L.comp K.subtype) (R.comp K.subtype) hS

/-- Transfer on any retained subspace, with the actual physical action. -/
theorem chord_passage (hl : l < s) (he : ε ≤ 1/8) (hg : γ ≤ 1/8)
    (K : Submodule ℝ V) :
    Passage (fun z : K => squaredTrace a g w J ν b (Lmap a g w J ν b z.val))
      (fun z : K => squaredTrace a g w J ν b (Rmap a g w J ν b z.val))
      (fun z : K => ∫ t in Ioc l s, chordBase a w J z.val t -
        3*M * lowSquare ν (pathValue f z.val.val l s t))
      ((s-l) * b.data.phaseRate) := by
  intro S B hS
  exact passage_on b.data (b.coordinates (sample a g w J ν).regular) b.pos he
    a.scale.kinetic hg (sub_pos.mpr hl) K (Lmap a g w J ν b) (Rmap a g w J ν b)
    (fun z => ∫ t in Ioc l s, chordBase a w J z t - 3*M * lowSquare ν (pathValue f z.val l s t))
    (lifted_integral a g w J ν b hl) hS

end DrumProof.Grid.Mask.PhysicalSlice
