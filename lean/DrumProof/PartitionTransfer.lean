-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.ChordPassage
public import DrumProof.TraceEnds
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Mask.Partition
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

open Phase Phase.Channel Frequency ProjectionLoss PhysicalSlice Module

variable {d : ℕ} [NeZero (d-1)] {F Z : Set (E d)} {e : E d} {f : Frame e}
    {I : Index d → Set ℝ} {H α ε q r γ M A J ρ : ℝ}
    {V : Submodule ℝ (E d → ℝ)} {p : ℝ → ℝ} {x : ℕ → ℝ}
    (w : Partition F f I H α p V) (a : Prototype d α H γ ε q r)
    (g : Prototype.Rates d γ A) (hz : BoxUnion Z) (he : ‖e‖ = 1) (v : w.Slices x)

theorem chain [FiniteDimensional ℝ V] (hi : Activation F f H α I)
    (hx : w.Admissible x) (hv : V ≤ testFunctions F) (K : Submodule ℝ V)
    (hs : ∀ z : K, z ≠ 0 → w.chordAction a v Z M J z.val < 0)
    (U : ∀ j, Submodule ℝ (sectionSpace (sectionMeas (v j))))
    [∀ j, FiniteDimensional ℝ (U j)] (h : ∀ j, (v j).nodes ≤ U j)
    (ρ : ℝ) (c : Fin w.n → ℝ)
    (ht : ∀ j, Passage (fun z : K => traceAt a (v j) ρ ((v j).leftIn (h j) z.val))
      (fun z : K => traceAt a (v j) ρ ((v j).rightIn (h j) z.val))
      (fun z : K => ∫ t in Ioc (w.a j) (w.a (j.val+1)), chordDensity a (v j) Z M J z.val t)
      (c j)) :
    π * finrank ℝ K ≤ ∑ i, c i := by
  refine finite_transfer (V := ↥K) (n := w.n)
    (fun j z => traceAt a (v j) ρ ((v j).leftIn (h j) z.val))
    (fun j z => traceAt a (v j) ρ ((v j).rightIn (h j) z.val))
    (fun j z => ∫ t in Ioc (w.a j) (w.a (j.val+1)), chordDensity a (v j) Z M J z.val t)
    c ht ?_ ?_ ?_ hs
  · intro j hj
    funext z
    have hz : (v j).leftIn (h j) z.val = 0 := Subtype.ext (w.left_zero v hv j hj z.val)
    simp [hz,traceAt]
  · intro j hj
    funext z
    have hz : (v j).rightIn (h j) z.val = 0 := Subtype.ext (w.right_zero v hv j hj z.val)
    simp [hz,traceAt]
  intro i j hij
  funext z
  exact w.adjacent_match v a hi hx hv i j hij ρ (h i) (h j) z.val z.val

/-- The actual negative trial space after imposing the joint conditions. -/
theorem transfer_on_kernel [FiniteDimensional ℝ V] (hi : Activation F f H α I)
    (hx : w.Admissible x) (hv : V ≤ testFunctions F)
    (hε : ε ≤ 1/8) (hγ : γ ≤ 1/8) (K : Submodule ℝ V)
    (hs : ∀ z : K, z ≠ 0 → w.chordAction a v Z M J z.val < 0)
    (ρ : ℝ) (b : ∀ i, (w.atNode a g hz he J v i).u.Enlargement
      (w.atNode a g hz he J v i).nodes (3*M) γ ρ) :
    π * finrank ℝ K ≤ ∑ i : Fin w.n, w.width i * (b i).data.phaseRate := by
  let U (j : Fin w.n) : Submodule ℝ (sectionSpace (sectionMeas (v j))) := (b j).U
  let _ : ∀ j, FiniteDimensional ℝ (U j) := fun j => (b j).finite
  have h (j) : (v j).nodes ≤ U j := (b j).contains
  refine w.chain a v hi hx hv K hs U h ρ (fun j => w.width j * (b j).data.phaseRate) ?_
  intro j S B hS
  let _ := interval_finite hz he f (w.a j) (w.a (j.val+1))
  exact chord_passage a g (v j) J (intervalMeasure Z f (w.a j) (w.a (j.val+1))) (b j)
    (w.step j j.isLt) hε hγ K hS

end DrumProof.Grid.Mask.Partition
