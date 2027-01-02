-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.BVProjection
public import DrumProof.BVJump
public import DrumProof.BVPlane
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

namespace BV
open Geom Rough
open scoped symmDiff
variable {d : ℕ} {U O : Set (E d)} {e : E d} {f : Frame e} {C : ℝ}
    {μ : Measure (E d)} {n : E d → E d}
    {ν : ℝ → Measure (E (d-1))} {σ : E (d-1) → Measure ℝ}


theorem PerimeterData.control [IsFiniteMeasure μ] (h : PerimeterData U μ n)
    (hd : Duality d) (ho : IsOpen O)
    {X : E d → E d} (hx : Test O X) :
    (∫ x in U, divField X x) ≤ μ.real O := by
  have hsup := hd μ inferInstance n h.normal (fun x => (h.unit x).le) O ho
  simp only [h.unit,setIntegral_const,smul_eq_mul,mul_one] at hsup
  exact hsup.1 ⟨X,hx,h.polar X hx.1 hx.2.1⟩

theorem Axial.toLines [IsFiniteMeasure μ] (h : Axial U f σ) (ho : IsOpen U)
    (hp : PerimeterData U μ n) (hd : Duality d) : Lines U f μ σ := by
  refine ⟨h.jump ho,?_⟩
  intro A I O ha hi hO hsub
  obtain ⟨hu,hl⟩ := h.slicing A I ha hi
  refine ⟨hu,hl.2 ?_⟩
  rintro _ ⟨X,⟨hx,hc,hn,hs⟩,_,rfl⟩
  apply hp.control hd hO
  refine ⟨hx,hc,hn,hs.trans ?_⟩
  rintro _ ⟨⟨t,y⟩,⟨ht,hy⟩,rfl⟩
  exact hsub y hy t ht

theorem surface (hd : Duality d) (hs : Slicing d C) (hp : PerimeterFacts d) :
    SurfaceFacts d C := by
  intro U hU hper
  obtain ⟨μ,n,hμ,h⟩ := hp U hU hper
  refine ⟨μ,n,hμ,h.normal,h.unit,?_,?_,?_⟩
  · filter_upwards [h.tangent] with p hpt
    exact ⟨hpt.1,hpt.2.limit (h.unit _)⟩
  · intro e he f
    obtain ⟨ν,hν⟩ := hs U hU e he (hper.cross e) f
    exact ⟨ν,hν.slices he,h.coarea hd he hν⟩
  intro e he f
  obtain ⟨σ,hσ⟩ := h.lines e he f
  exact ⟨σ,hσ.toLines hU.1 h hd⟩

theorem finite (hd : 2 ≤ d) (hi : Slice.LineBound) (hc : 0 < C)
    (hs : Slicing d C) : FiniteSaving d :=
  finite_saving_of_axes hd (fixed_axis hd hi hc hs.facts)

end BV

end DrumProof.Grid.Frequency
