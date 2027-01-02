-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.TubeMotion
public import DrumProof.GridCore
public import DrumProof.RankTrace
public import DrumProof.CoarseBasis
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Module
open scoped ENNReal InnerProductSpace symmDiff

set_option autoImplicit false

/-- The mixed upper-band trace for a capped finite-rank perturbation of the free
operator. The geometric cost uses the unit tube of the open core and the
remaining volume, and the rank is measured before compression. -/
theorem wall_band_trace {m : ℕ} {S K : Set (E m)}
    (hm : 1 ≤ m) (hS : MeasurableSet S) (hs : volume S ≠ ⊤)
    (ho : IsOpen K) (hks : K ⊆ S) (ht : volume (tube K 1) ≠ ⊤)
    (J : ℝ) {T : FourierSpace m →ₗ[ℝ] FourierSpace m} (hT : Barrier.Cap T)
    [FiniteDimensional ℝ (LinearMap.range (T - (sectionMetric hS).free))]
    {ι : Type} (b : HilbertBasis ι ℝ (sectionSpace hS)) :
    ∃ w : ℝ, HasSum (fun i => ⟪bandOp J hS ((sectionMetric hS).cut T (b i)),b i⟫_ℝ) w ∧
      w ≤ bandPrice m * (4 * (vol (tube K 1) + vol (S \ K))) +
        4 * finrank ℝ (LinearMap.range (T - (sectionMetric hS).free)) := by
  let p := vol (tube K 1) + vol (S \ K)
  have hp : vol (tube K 1) ≤ p := le_add_of_nonneg_right (vol_nonneg _)
  have he : vol (S ∆ K) ≤ p := by
    rw [symmDiff_def,sdiff_eq_empty.mpr hks,union_empty]
    exact le_add_of_nonneg_left (vol_nonneg _)
  have hp₀ := (vol_nonneg _).trans hp
  have h := tube_motion hs ho (measure_ne_top_of_subset hks hs) ht hp he
  obtain ⟨v,hv,hvsum⟩ := offband_trace hS hs J
    (motion_leak hS hs hm h (by positivity) (by positivity) J) b
  have hv' : v ≤ bandPrice m * (4*p) := hv.trans_eq (by unfold bandPrice; ring)
  let q := sectionMetric hS
  obtain ⟨hfin,hr⟩ := Barrier.cut_rank q (T := T) (B := q.free)
  obtain ⟨w,hw,hd⟩ := Barrier.rank_trace b (q.cut q.free) (q.cut T) (bandOp J hS)
    (Barrier.cut_sub_free_symm q hT) (Barrier.cut_sub_free_norm_le q hT)
    (band_contract J hS) hvsum
  refine ⟨w,hw,?_⟩
  have hr' : (finrank ℝ (LinearMap.range (q.cut T - q.cut q.free)) : ℝ) ≤
      finrank ℝ (LinearMap.range (T - q.free)) := Nat.cast_le.mpr hr
  calc
    w = v + (w - v) := by rw [add_comm,sub_add_cancel]
    _ ≤ _ := add_le_add hv' (((le_abs_self _).trans hd).trans
      (mul_le_mul_of_nonneg_left hr' (by norm_num)))

end DrumProof.Grid.Frequency
