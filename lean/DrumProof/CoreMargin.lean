-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.BallConditions
public import DrumProof.LowDifference
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Mask.PhysicalSlice
open Set MeasureTheory Frequency

set_option autoImplicit false

variable {d : ℕ} {F : Set (E d)} {e : E d} {f : Frame e}
    {I : Index d → Set ℝ} {H α ε q r γ l s x p : ℝ}
    {V : Submodule ℝ (E d → ℝ)}
    (a : Prototype d α H γ ε q r) (w : PhysicalSlice F f I H α l s x p V)

/-- Both traces over the closed cell are test functions on the enlarged section at x. -/
def Covered (_w : PhysicalSlice F f I H α l s x p V) : Prop :=
  ∀ (v : V) (t : ℝ), t ∈ Icc l s →
    sectionFn f v.val t ∈ testFunctions (enlarged F f H x) ∧
    sectionFn f (along e v.val) t ∈ testFunctions (enlarged F f H x)

/-- The common support of the trial space gives a single width for all sampled cells. -/
theorem covered_uniform [FiniteDimensional ℝ V] (hF : IsOpen F) (he : ‖e‖ = 1)
    (f : Frame e) (hv : V ≤ testFunctions F) :
    ∃ η : ℝ, 0 < η ∧ ∀ {I : Index d → Set ℝ} {H α l s x p : ℝ}
      (w : PhysicalSlice F f I H α l s x p V), x ∈ Ioo l s → s-l < η → Covered w := by
  obtain ⟨K,_,_,hK,η,hη,hm⟩ := node_margin hF he f hv
  refine ⟨η,hη,?_⟩
  intro I H α l s x p w hx hwidth v t ht
  have hdist : dist t x < η := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith only [ht.1, ht.2, hx.1, hx.2, hwidth]
  have hsub : sectionAt K f t ⊆ enlarged F f H x :=
    (hm t x hdist).trans subset_union_left
  have htest : testFunctions (sectionAt K f t) ≤ testFunctions (enlarged F f H x) :=
    fun _ hu => ⟨hu.1, hu.2.1, hu.2.2.trans hsub⟩
  have hu := hK v.property
  exact ⟨htest (section_test_fn f hu t), htest (section_test_fn f (along_test e hu) t)⟩

theorem representatives (hw : Covered w) (v : V) {t : ℝ} (ht : t ∈ Icc l s) :
    ∃ (u : core (sectionMeas w)) (z : sectionSpace (sectionMeas w)),
      sectionFn f v.val t =ᵐ[volume] u.val.val ∧
      sectionFn f (along e v.val) t =ᵐ[volume] z.val := by
  obtain ⟨hv,ha⟩ := hw v t ht
  obtain ⟨u,hu,hu'⟩ := section_test (sectionMeas w) hv
  obtain ⟨z,_,hz⟩ := section_test (sectionMeas w) ha
  exact ⟨⟨u,hu⟩,z,hu',hz⟩

end DrumProof.Grid.Mask.PhysicalSlice
