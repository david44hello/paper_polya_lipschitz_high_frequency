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
open TopologicalSpace
open scoped symmDiff

private theorem ae_fiber_pos {m : ℕ} {S : Set (ℝ × E m)} (hs : MeasurableSet S) :
    ∀ᵐ x : ℝ, ∀ᵐ y : E m, (x,y) ∈ S → 0 < volume {t | (t,y) ∈ S} := by
  have hm : Measurable (fun y => volume {t | (t,y) ∈ S}) :=
    measurable_measure_prodMk_right hs
  refine (Measure.ae_ae_comm (p := fun x y => (x,y) ∈ S →
    0 < volume {t | (t,y) ∈ S}) ?_).2 ?_
  · exact MeasurableSet.imp hs (measurableSet_lt measurable_const (hm.comp measurable_snd))
  apply Eventually.of_forall
  intro y
  by_cases hz : volume {t | (t,y) ∈ S} = 0
  · filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with x hx
    exact fun h => (hx h).elim
  exact Eventually.of_forall fun _ _ => pos_iff_ne_zero.mpr hz

/-- A countable basis makes the exceptional set independent of the open neighborhood. -/
private theorem ae_phase_pos {m : ℕ} {S : Set (ℝ × E m)} (hs : MeasurableSet S) :
    ∀ᵐ x : ℝ, ∀ᵐ y : E m, (x,y) ∈ S →
      ∀ I : Set ℝ, IsOpen I → x ∈ I → 0 < volume (I ∩ {t | (t,y) ∈ S}) := by
  have hb (J : countableBasis ℝ) := ae_fiber_pos
    (((isOpen_of_mem_countableBasis J.property).measurableSet.preimage measurable_fst).inter hs)
  filter_upwards [ae_all_iff.2 hb] with x hx
  filter_upwards [ae_all_iff.2 hx] with y hy
  intro hxy I hi hxi
  obtain ⟨J,hJ,hxJ,hJI⟩ := (isBasis_countableBasis ℝ).exists_subset_of_mem_open hxi hi
  refine lt_of_lt_of_le (hy ⟨J,hJ⟩ ⟨hxJ,hxy⟩) (measure_mono ?_)
  exact fun _ ht => ⟨hJI ht.1,ht.2⟩

theorem Axial.jump {d : ℕ} {U : Set (E d)} {e : E d} {f : Frame e} {σ : E (d-1) → Measure ℝ}
    (h : Axial U f σ) (ho : IsOpen U) :
    ∀ᵐ x : ℝ, ∀ᵐ t : ℝ, ∀ᵐ y, y ∈ sectionAt U f x ∆ sectionAt U f t →
      ∀ I : Set ℝ, IsOpen I → Convex ℝ I → x ∈ I → t ∈ I → 1 ≤ (σ y).real I := by
  have hs := ho.measurableSet.preimage f.continuous_point.measurable
  have hin := ae_phase_pos hs
  have hout := ae_phase_pos hs.compl
  filter_upwards [hin,hout] with x hx hx'
  filter_upwards [hin,hout] with t ht ht'
  filter_upwards [hx,hx',ht,ht',h.mixed] with y hxi hxo hti hto hm
  intro hy I hi hc hxI htI
  rcases mem_symmDiff.mp hy with ⟨hxy,hty⟩ | ⟨hty,hxy⟩
  · exact hm I hi hc (hxi hxy I hi hxI) (hto hty I hi htI)
  exact hm I hi hc (hti hty I hi htI) (hxo hxy I hi hxI)

end BV

end DrumProof.Grid.Frequency
