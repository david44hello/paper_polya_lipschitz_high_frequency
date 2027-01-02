-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.PacketWindow
public import DrumProof.JointMesh
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Mask.Partition
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

open Frequency PhysicalSlice

variable {d : ℕ} {F : Set (E d)} {e : E d} {f : Frame e}
    {I : Index d → Set ℝ} {H α ε q r γ ω : ℝ}
    {V : Submodule ℝ (E d → ℝ)} {u : E d → ℝ}
    (a : Prototype d α H γ ε q r)

private theorem neighboring {l z z' s x y p p' : ℝ}
    (w : PhysicalSlice F f I H α l z x p V) (b : PhysicalSlice F f I H α z' s y p' V)
    (hi : Activation F f H α I) (hx : x ∈ Ioo l z) (hy : y ∈ Ioo z' s)
    (hc : ∀ t ∈ Ioo l z, ∀ i, x ∈ I i ↔ t ∈ I i)
    (hd : ∀ t ∈ Ioo z' s, ∀ i, y ∈ I i ↔ t ∈ I i)
    (hu : u ∈ testFunctions F) (he : z = z') :
    endpointTerm a w u ω z = endpointTerm a b u ω z' := by
  subst z'
  exact endpoint_match a w b hi hx hy hc hd hu

variable {p : ℝ → ℝ} {x : ℕ → ℝ} (w : Partition F f I H α p V) (v : w.Slices x)

def packetMass (u : E d → ℝ) :=
  ∑ j : Fin w.n, ∫ t in Ioc (w.a j) (w.a (j.val+1)), projectionMass a (v j) u t

/-- Sharp axial inequality on an arbitrary finite subdivision. Each weight
is attached to a whole activation, including across artificial cuts. -/
theorem axial_packets (hi : Activation F f H α I) (hx : w.Admissible x)
    (hu : u ∈ testFunctions F) :
    π^2 * packetMass a w v u ≤ packetMass a w v (along e u) := by
  apply close_frequency
  intro ω ho ho'
  unfold packetMass
  rw [Finset.mul_sum]
  let G := fun j : Fin w.n => endpointTerm a (v j) u ω
  have ha (j : Fin w.n) := (hx j j.isLt).1
  have hc (j : Fin w.n) := w.fixed j j.isLt (x j) (ha j)
  refine sum_cuts w.a _ _ G ?_ ?_ ?_ ?_
  · intro i
    exact packet_interval a (v i) hi (ha i) (hc i) hu ho ho'
  · intro i _
    exact endpoint_empty a (v i) hu (fun h => lt_irrefl _ (w.domain _ h).1)
  · intro i _
    exact endpoint_empty a (v i) hu (fun h => lt_irrefl _ (w.domain _ h).2)
  intro i j h
  exact neighboring a (v i) (v j) hi (ha i) (ha j) (hc i) (hc j) hu (congrArg w.a h)

def packetCorrection (u : E d → ℝ) :=
  penalty ε * packetMass a w v u - (ε/100) * packetMass a w v (along e u)

theorem correction_nonpos (hi : Activation F f H α I) (hx : w.Admissible x)
    (hu : u ∈ testFunctions F) :
    packetCorrection a w v u ≤ 0 := by
  have he := a.scale.eps
  have h := mul_le_mul_of_nonneg_left (axial_packets a w v hi hx hu)
    (show 0 ≤ ε/100 by positivity)
  unfold packetCorrection penalty
  linarith only [h]

end DrumProof.Grid.Mask.Partition
