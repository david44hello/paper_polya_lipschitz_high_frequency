-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.OccupationGap
public import DrumProof.StripFubini
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

open Module Barrier

variable {n : ℕ} {s : Finset (Row n)} {H η l c C t : ℝ} {k : ℤ}

def stripSquare (H l : ℝ) (s : Finset (Row n)) (u : E (n+1) → ℝ) :=
  ∑ p ∈ s, ∫ z in baseCube H p, ∫ r in Ioc (sInf p.2) (sInf p.2+l),
    u ((firstFrame n).point (r,z)) ^ 2

theorem strip_square_congr {u v : E (n+1) → ℝ} (he : u =ᵐ[volume] v)
    (H l : ℝ) (s : Finset (Row n)) : stripSquare H l s u = stripSquare H l s v := by
  have ha := (orient_measure (firstFrame n) (firstAxis_norm n)).quasiMeasurePreserving.ae he
  have hb : ∀ᵐ z : E n, ∀ᵐ r : ℝ, u ((firstFrame n).point (r,z)) =
      v ((firstFrame n).point (r,z)) := Measure.ae_ae_of_ae_prod ha
  unfold stripSquare
  refine Finset.sum_congr rfl fun p _ => integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae hb] with z hz
  exact integral_congr_ae ((ae_restrict_of_ae hz).mono fun _ h => congrArg (· ^ 2) h)

/-- Representatives used for the surface term are fixed on the lines.
The volume equivalence class alone does not define values at the walls. -/
structure AxialMode (H : ℝ) (s : Finset (Row n)) (v : RealSpace (n+1)) (a : ℝ) where
  u : E (n+1) → ℝ
  g : E (n+1) → ℝ
  rep : u =ᵐ[volume] v
  um : Measurable u
  gm : Measurable g
  finite : MemLp g 2
  absolute : ∀ᵐ z : E n, ∀ p ∈ s, z ∈ baseCube H p →
    AbsolutelyContinuousOnInterval (fun r => u ((firstFrame n).point (r,z)))
      (sInf p.2) (sInf p.2+1)
  derivative : ∀ᵐ z : E n, ∀ᵐ r : ℝ, deriv (fun x => u ((firstFrame n).point (x,z))) r =
    g ((firstFrame n).point (r,z))
  wall : Integrable (fun x => u x ^ 2) (leftWalls H s)
  energy : Integrable (fun ξ => kin ξ * ‖𝓕 (toC v) ξ‖^2)
  bound : (∫ ξ, kin ξ * ‖𝓕 (toC v) ξ‖^2) + (∫ x, u x^2 ∂leftWalls H s) ≤ a

def endMass {v : RealSpace (n+1)} {a : ℝ} (q : AxialMode H s v a) :=
  ∫ x, q.u x^2 ∂leftWalls H s

end DrumProof.Grid.Frequency
