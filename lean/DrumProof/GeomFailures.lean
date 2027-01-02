-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.GeomData
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency.Geom
open Set MeasureTheory

set_option autoImplicit false

theorem failures_measurable {d : ℕ} {U : Set (E d)} (hU : IsOpen U)
    {e : E d} (he : ‖e‖ = 1) (f : Frame e) (R a : ℝ) {k : ℝ} (hk : 0 < k) :
    MeasurableSet (failures U f R a k) := by
  have ho : IsOpen (dilateSet k (stretch U e 1)) := by
    rw [stretch_one]
    exact hU.preimage (show Continuous (fun z : E d => k⁻¹ • z) by fun_prop)
  have hm := (Rough.regular_measurable ho f R a).compl.preimage
    (show Measurable (fun p : ℝ × E (d-1) => (k * p.1,k • p.2)) by fun_prop)
  change MeasurableSet {p : ℝ × E (d-1) |
    ¬ Rough.regular (sectionAt (dilateSet k (stretch U e 1)) f (k * p.1)) R a (k • p.2)} at hm
  simpa only [Rough.section_scale he f hk one_pos,mul_one,inv_mul_cancel_left₀ hk.ne',
    failures] using hm

/-- The transverse isometry realizes any open set as the zero-height section. -/
theorem slice_failures {m : ℕ} {F : Set (E m)} (ho : IsOpen F) (R a : ℝ) {k : ℝ} (hk : 0 < k) :
    MeasurableSet {y | ¬ Rough.regular (dilateSet k F) R a y} := by
  let e : E (m+1) := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  obtain ⟨f⟩ := Frame.exists_frame (Nat.succ_pos m) he
  obtain ⟨U,hU,hF⟩ := f.trans.isometry.isEmbedding.isInducing.isOpen_iff.mp ho
  have hs : sectionAt U f 0 = F := by
    rw [← hF]
    ext y
    simp only [sectionAt,Frame.point,zero_smul,zero_add,mem_ofPred_eq,mem_preimage]
  have hm := (failures_measurable hU he f R a hk).preimage
    (show Measurable (fun y : E m => ((0 : ℝ),k⁻¹ • y)) by fun_prop)
  change MeasurableSet {y : E m |
    ¬ Rough.regular (dilateSet k (sectionAt U f 0)) R a (k • k⁻¹ • y)} at hm
  simpa only [hs,smul_inv_smul₀ hk.ne'] using hm

end DrumProof.Grid.Frequency.Geom
