-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.TrialPassage
public import DrumProof.SectionNodes
public import DrumProof.WindowSum
import Mathlib.Tactic

set_option autoImplicit false

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory

variable {d : ℕ} {F : Set (E d)} {e : E d}

/-- The Fourier trace at a fixed height, taken on the full transverse space. -/
def axisTrace (f : Frame e) {V : Submodule ℝ (E d → ℝ)} (hv : V ≤ testFunctions F)
    (l : ℝ) : V →ₗ[ℝ] FourierSpace (d-1) :=
  (sectionMetric (MeasurableSet.univ (α := E (d-1)))).J.comp
    (node_trace f hv MeasurableSet.univ l (subset_univ _)).choose

private theorem axisTrace_eq (f : Frame e) {V : Submodule ℝ (E d → ℝ)}
    (hv : V ≤ testFunctions F) (l : ℝ) (z : V) (u : RealSpace (d-1))
    (hu : sectionFn f z.val l =ᵐ[volume] u) :
    axisTrace f hv l z = fourierEmbedding (d-1) u := by
  let h := node_trace f hv MeasurableSet.univ l (subset_univ _)
  change fourierEmbedding (d-1) (h.choose z).val = _
  exact congrArg (fourierEmbedding (d-1)) (Lp.ext ((h.choose_spec.2 z).symm.trans hu))

theorem axisTrace_zero (f : Frame e) {V : Submodule ℝ (E d → ℝ)}
    (hv : V ≤ testFunctions F) (l : ℝ) (hl : ¬ (sectionAt F f l).Nonempty) :
    axisTrace f hv l = 0 := by
  apply LinearMap.ext
  intro z
  refine (axisTrace_eq f hv l z 0 ?_).trans (map_zero (fourierEmbedding (d-1)))
  rw [Mask.Partition.empty_section f (hv z.property) hl]
  exact (Lp.coeFn_zero ℝ 2 volume).symm

/-- Both endpoint traces of a short interval can be realized in the smooth core
of any measurable set containing the section at an interior height. -/
theorem trace_nodes {V : Submodule ℝ (E d → ℝ)} [FiniteDimensional ℝ V]
    (hF : IsOpen F) (he : ‖e‖ = 1) (f : Frame e) (hv : V ≤ testFunctions F) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ l s t : ℝ, l < t → t < s → s-l < δ →
      ∀ (S : Set (E (d-1))) (hS : MeasurableSet S), sectionAt F f t ⊆ S →
        ∃ x y : V →ₗ[ℝ] sectionSpace hS,
          (∀ z, x z ∈ core hS) ∧ (∀ z, y z ∈ core hS) ∧
          (∀ z : V, sectionFn f z.val l =ᵐ[volume] (x z).val) ∧
          (∀ z : V, sectionFn f z.val s =ᵐ[volume] (y z).val) ∧
          (sectionMetric hS).J.comp x = axisTrace f hv l ∧
          (sectionMetric hS).J.comp y = axisTrace f hv s := by
  obtain ⟨K,_,_,hK,δ,hδ,hm⟩ := node_margin hF he f hv
  refine ⟨δ,hδ,?_⟩
  intro l s t hlt hts hw S hS ht
  have hl := hm l t (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith only [hlt,hts,hw])
  have hs := hm s t (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith only [hlt,hts,hw])
  obtain ⟨x,y,N,_,hN,hx,hy,hxl,hys⟩ := node_pair f hK hS l s (hl.trans ht) (hs.trans ht)
  exact ⟨x,y,fun z => hN (hx (LinearMap.mem_range_self x z)),
    fun z => hN (hy (LinearMap.mem_range_self y z)),hxl,hys,
    LinearMap.ext fun z => (axisTrace_eq f hv l z (x z).val (hxl z)).symm,
    LinearMap.ext fun z => (axisTrace_eq f hv s z (y z).val (hys z)).symm⟩

end DrumProof.Grid.Frequency
