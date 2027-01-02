-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.SliceAction
public import DrumProof.HeightPenalty
public import DrumProof.LocalPotential
public import DrumProof.WindowSum
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Mask.Partition
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

open Frequency PhysicalSlice

variable {d : ℕ} {F Z : Set (E d)} {e : E d} {f : Frame e}
    {I : Index d → Set ℝ} {H α ε q r γ M J : ℝ}
    {V : Submodule ℝ (E d → ℝ)} {u : E d → ℝ}
    {p : ℝ → ℝ} {x : ℕ → ℝ}
    (w : Partition F f I H α p V) (a : Prototype d α H γ ε q r) (v : w.Slices x)

def sliceAction (Z : Set (E d)) (M J : ℝ) (u : E d → ℝ) (j : Fin w.n) (t : ℝ) :=
  unperturbed a (v j) J u t - 3*M * localMass Z f u t

def originalAction (Z : Set (E d)) (M J : ℝ) (u : E d → ℝ) :=
  ∑ j : Fin w.n, ∫ t in Ioc (w.a j) (w.a (j.val+1)), w.sliceAction a v Z M J u j t

private theorem sum_terms {s : Set ℝ} {f g h k m : ℝ → ℝ} (a b c : ℝ)
    (hf : IntegrableOn f s) (hg : IntegrableOn g s) (hh : IntegrableOn h s)
    (hk : IntegrableOn k s) (hm : IntegrableOn m s) :
    (∫ t in s, f t + g t + a * h t - b * k t - c * m t) =
      (∫ t in s, f t) + (∫ t in s, g t) + a * (∫ t in s, h t) -
        b * (∫ t in s, k t) - c * (∫ t in s, m t) := by
  have hi₁ : IntegrableOn (fun t => f t + g t) s := hf.add hg
  have hi₂ : IntegrableOn (fun t => f t + g t + a*h t) s := hi₁.add (hh.const_mul a)
  have hi₃ : IntegrableOn (fun t => f t + g t + a*h t - b*k t) s := hi₂.sub (hk.const_mul b)
  rw [integral_sub hi₃ (hm.const_mul c),integral_sub hi₂ (hk.const_mul b),
    integral_add hi₁ (hh.const_mul a),integral_add hf hg,integral_const_mul,integral_const_mul,
    integral_const_mul]

/-- Exact action before interpolation and before regularizing any
finite-dimensional path system. The mask and the packet terms may vary
from one interval to another. -/
theorem original_eq (hd : 1 ≤ d) (he : ‖e‖ = 1) (hz : BoxUnion Z)
    (hu : u ∈ testFunctions F) (M J : ℝ) :
    w.originalAction a v Z M J u =
      w.comparisonEnergy a v Z M J u + packetCorrection a w v u := by
  obtain ⟨hL,hL'⟩ := local_total hd f he hz hu
  have hl := w.interval_total hL (fun _ => local_empty f Z hu)
  rw [hL'] at hl
  have hp (j : Fin w.n) {g : E d → ℝ} (hg : g ∈ testFunctions F) :
      IntegrableOn (projectionMass a (v j) g) (Ioc (w.a j) (w.a (j.val+1))) :=
    (projection_continuous a (v j) hg).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h (j : Fin w.n) := sum_terms (penalty ε) (ε/100) (3*M)
    (density_energy hd f he hu γ J).1.integrableOn
    (height_penalty hd f he hu γ (PhysicalSlice.penalty_set a (v j)).1).integrableOn
    (hp j hu) (hp j (along_test e hu)) hL.integrableOn
  unfold originalAction sliceAction unperturbed
  simp_rw [h]
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,
    w.density_sum hd he hu γ J,hl]
  unfold comparisonEnergy maskIntegral packetCorrection packetMass
  ring

theorem original_le (hd : 1 ≤ d) (he : ‖e‖ = 1) (hz : BoxUnion Z)
    (hi : Activation F f H α I) (hx : w.Admissible x) (hu : u ∈ testFunctions F) (M J : ℝ) :
    w.originalAction a v Z M J u ≤ w.comparisonEnergy a v Z M J u := by
  rw [w.original_eq a v hd he hz hu]
  exact add_le_of_nonpos_right (correction_nonpos a w v hi hx hu)

end DrumProof.Grid.Mask.Partition
