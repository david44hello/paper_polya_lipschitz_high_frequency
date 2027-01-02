-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.BoundaryMissing
public import DrumProof.LayerPacking
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Metric
open scoped ENNReal symmDiff

set_option autoImplicit false

/-- Each discarded center supplies a disjoint ball in the symmetric difference. -/
theorem boundary_bad_volume {m n : ℕ} (hm : 1 ≤ m) {K S : Set (E m)}
    (ho : IsOpen S) (hc : Convex ℝ S) (hf : volume S ≠ ⊤) (hk : volume K ≠ ⊤)
    {w : ℝ} (hw : 0 < w) (y : Fin n → E m)
    (hy : Pairwise fun i j => 3*w < dist (y i) (y j))
    (hin : ∀ i, ball (y i) (w/2) ⊆ K)
    (hout : ∀ i, ∃ z, ball z (w/8) ⊆ ball (y i) w \ K) :
    ∃ g : Finset (Fin n), (∀ i ∈ g, ball (y i) (w/4) ⊆ S ∧
      ∃ u ∈ frontier S, dist u (y i) < 2*w) ∧
      (n - g.card : ℝ) * (packVolume m*(w/8)^m) ≤ vol (S ∆ K) := by
  classical
  let g := Finset.univ.filter fun i => ball (y i) (w/4) ⊆ S ∧
    ∃ u ∈ frontier S, dist u (y i) < 2*w
  refine ⟨g,fun i hi => (Finset.mem_filter.mp hi).2,?_⟩
  let b := gᶜ
  have hball (i : b) : ∃ z, ball z (w/8/2) ⊆ ball (y i) w ∩ (S ∆ K) := by
    rw [show w/8/2 = w/16 by ring]
    apply bad_center_ball ho hc (hin i) (hout i)
    exact fun h => Finset.mem_compl.mp i.property (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  choose z hz using hball
  have hd : Pairwise (fun i j : b => Disjoint (ball (z i) (w/8/2)) (ball (z j) (w/8/2))) := by
    intro i j hij
    have hne : i.val ≠ j.val := fun h => hij (Subtype.ext h)
    have hsep : Disjoint (ball (y i) w) (ball (y j) w) :=
      ball_disjoint_ball (by linarith only [hw,hy hne])
    exact hsep.mono ((hz i).trans inter_subset_left) ((hz j).trans inter_subset_left)
  have he := measureReal_iUnion_fintype (μ := volume) (f := fun i => ball (z i) (w/8/2)) hd
    (fun _ => measurableSet_ball) (fun _ => measure_ball_lt_top.ne)
  have hg : g.card ≤ n := by simpa using g.card_le_univ
  simp only [pack_volume hm _ (by positivity : 0 < w/8),Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,Fintype.card_coe,b,Finset.card_compl,Fintype.card_fin,Nat.cast_sub hg] at he
  rw [← he]
  exact measureReal_mono (iUnion_subset fun i => (hz i).trans inter_subset_right)
    (measure_symmDiff_ne_top hf hk)

end DrumProof.Grid.Frequency
