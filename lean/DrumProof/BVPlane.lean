-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.GeomResults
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

theorem PlaneArea.limit {p v : E d} (h : PlaneArea μ p v) (hv : ‖v‖ = 1) :
    PlaneLimit μ p v := by
  obtain ⟨g,hlim⟩ := h
  have hc : IsFiniteMeasureOnCompacts (Measure.map g.trans volume) := by
    constructor
    intro K hK
    rw [Measure.map_apply g.trans.continuous.measurable hK.measurableSet]
    obtain ⟨R,hR⟩ := hK.isBounded.subset_ball 0
    refine (measure_mono (t := ball (0:E (d-1)) R) ?_).trans_lt measure_ball_lt_top
    intro x hx
    have hh : g.trans x ∈ ball 0 R := hR hx
    rwa [mem_ball_zero_iff,g.trans.norm_map,← mem_ball_zero_iff] at hh
  refine ⟨_,inferInstance,?_,hlim⟩
  intro e he hne
  have hz : proj v e ≠ 0 := by
    intro hz
    have hh : e = ⟪e,v⟫_ℝ • v := sub_eq_zero.mp hz
    have ha : ⟪e,v⟫_ℝ^2 = 1 := by
      have hn := congrArg (fun x : E d => ‖x‖^2) hh
      simp only [norm_smul,Real.norm_eq_abs,sq_abs,hv,he,one_pow,mul_one] at hn
      exact hn.symm
    apply hne
    unfold proj
    rw [real_inner_comm e v]
    have heq : ⟪e,v⟫_ℝ • e = v :=
      calc
        _ = ⟪e,v⟫_ℝ • (⟪e,v⟫_ℝ • v) := congrArg (⟪e,v⟫_ℝ • ·) hh
        _ = v := by rw [smul_smul,← sq,ha,one_smul]
    rw [heq,sub_self]
  obtain ⟨u,hu,hu'⟩ := projected hv g e
  have un : u ≠ 0 := norm_ne_zero_iff.mp (hu.trans_ne (norm_ne_zero_iff.mpr hz))
  let P := LinearMap.ker ((innerₗ (E (d-1))).flip u)
  have hn : P ≠ ⊤ := by
    intro ht
    have hm : u ∈ P := by rw [ht]; exact Submodule.mem_top
    exact inner_self_ne_zero.mpr un (show ⟪u,u⟫_ℝ = 0 from hm)
  rw [Measure.map_apply g.trans.continuous.measurable
    (measurableSet_eq_fun (by fun_prop) measurable_const)]
  have hp : g.trans ⁻¹' {z | ⟪z,e⟫_ℝ = 0} = (P : Set (E (d-1))) := by
    ext x
    change ⟪g.trans x,e⟫_ℝ = 0 ↔ ⟪x,u⟫_ℝ = 0
    rw [hu']
  rw [hp]
  exact Measure.addHaar_submodule volume P hn

end BV

end DrumProof.Grid.Frequency
