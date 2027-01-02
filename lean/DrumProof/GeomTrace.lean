-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.GeomBall
public import DrumProof.GeomCylinder
public import DrumProof.GeomSection
public import DrumProof.GeomPlane
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

namespace Geom
open Rough
open scoped symmDiff
variable {m d : ℕ} {U : Set (E d)} {e : E d} {f : Frame e} {C R a k L : ℝ}

variable {μ : Measure (E d)} {p n : E d} {s : ℝ}

private theorem three_terms {A B C D W Z : Set (E m)}
    (hf : volume W ≠ ⊤) (hs : C ∆ D ⊆ Z) :
    vol (W ∩ (A ∆ D)) ≤ vol (W ∩ (A ∆ B)) + vol (W ∩ (B ∆ C)) + vol (W ∩ Z) := by
  have hsub : W ∩ (A ∆ D) ⊆ (W ∩ (A ∆ B)) ∪ (W ∩ (B ∆ C)) ∪ (W ∩ Z) := by
    simp only [symmDiff_def] at hs ⊢
    tauto_set
  have hne (X) : volume (W ∩ X) ≠ ⊤ := measure_ne_top_of_subset inter_subset_left hf
  exact (measureReal_mono hsub (measure_union_ne_top
    (measure_union_ne_top (hne _) (hne _)) (hne _))).trans
    ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl))

private theorem commute (f : Frame e) (x : ℝ) (A B : Set (E d)) :
    sectionAt (A ∆ B) f x = sectionAt A f x ∆ sectionAt B f x := by
  ext
  simp only [sectionAt,mem_symmDiff,mem_ofPred_eq]

/-- Compare the zero slice first to a nearby height, then to the ambient
tangent plane there and finally to the section of the plane through zero. -/
theorem trace_estimate (ho : IsOpen U) (he : ‖e‖ = 1) (f : Frame e)
    (hv : Vertical U f μ (chart f he p).1) (hn : ‖n‖ = 1)
    (hr : 0 < R) (hk : 0 < k) (hs : 0 < s) (hs' : s ≤ 1)
    {v : E (d-1)} (hv' : 0 < ‖v‖) (hproj : ∀ y, ⟪f.trans y,n⟫_ℝ = ⟪y,v⟫_ℝ) :
    vol (ball (0:E (d-1)) R ∩ (sectionAt (enlarged U p k) f 0 ∆
      Rough.halfspace 0 (‖v‖⁻¹ • v))) ≤
      scaledMass μ p k (innerWindow e (R+1) s) + planeError U p n (R+1) k / (2*s) +
        vol (ball (0:E (d-1)) R ∩ {y | |⟪y,v⟫_ℝ| ≤ s}) := by
  have h₁ : MeasurableSet (enlarged U p k) :=
    ho.measurableSet.preimage (show Measurable (fun z => p + k⁻¹ • z) by fun_prop)
  have h₂ : MeasurableSet (Rough.halfspace 0 n) :=
    (isOpen_lt (show Continuous (fun z => ⟪z-(0:E d),n⟫_ℝ) by fun_prop)
      continuous_const).measurableSet
  have h₃ := ball_average he f (h₁.symmDiff h₂) hr hs hs'
  obtain ⟨t,ht,hwidth,hvol⟩ := (h₃.and_eventually ((ae_restrict_mem
    (μ := volume) (measurableSet_Ioo (a := -s) (b := s))).and (hv.scale he f hr hk hs hs'))).exists
  rw [commute] at ht
  have h := halfspace_slice he f hn hv' hproj (abs_le.mpr ⟨hwidth.1.le,hwidth.2.le⟩)
  exact (three_terms (B := sectionAt (enlarged U p k) f t) measure_ball_lt_top.ne h).trans
    (add_le_add (add_le_add hvol ht) le_rfl)

end Geom

end DrumProof.Grid.Frequency
