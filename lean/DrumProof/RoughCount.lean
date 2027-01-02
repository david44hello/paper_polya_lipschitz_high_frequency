-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.RoughBad
public import DrumProof.LayerPacking
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency.Rough
open Set MeasureTheory Metric
open scoped ENNReal symmDiff

set_option autoImplicit false

/-- Each discarded anchor supplies a disjoint ball in the union of the
symmetric difference and the exceptional set. -/
theorem count_bad {m n : ℕ} (hm : 1 ≤ m) {w : ℝ} (hw : 32 ≤ w)
    {K A D : Set (E m)} (ho : IsOpen K) (hf : volume K ≠ ⊤)
    (ha : volume A ≠ ⊤) (hd : volume D ≠ ⊤)
    (hp : ∀ y, ball y (2*w) ⊆ D ∨ Flat.Plane K (4*w) 1 y)
    {p : Fin n → E m} (hs : Pairwise fun i j => 2*w ≤ dist (p i) (p j))
    (hin : ∀ i, ball (p i) (w/4) ⊆ A)
    (hout : ∀ i, ∃ z : E m, ball z (w/8) ⊆ ball (p i) w \ A) :
    ∃ g : Finset (Fin n), (∀ i ∈ g, ball (p i) 1 ⊆ K) ∧
      (∀ i ∈ g, ball (p i) 1 ⊆ tube K (3*w)) ∧
      (n - g.card : ℝ) * (packVolume m * (w/16)^m) ≤ vol (K ∆ A) + vol D := by
  classical
  let g := Finset.univ.filter fun i => ball (p i) 1 ⊆ K ∧ ball (p i) 1 ⊆ tube K (3*w)
  refine ⟨g,fun i hi => (Finset.mem_filter.mp hi).2.1,
    fun i hi => (Finset.mem_filter.mp hi).2.2,?_⟩
  let b := gᶜ
  have hball (i : b) : ∃ z, ball z (w/16/2) ⊆ ball (p i) w ∩ ((K ∆ A) ∪ D) := by
    rw [show w/16/2 = w/32 by ring]
    apply bad ho hw (hin i) (hout i) (hp (p i))
    exact fun h => Finset.mem_compl.mp i.property (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  choose z hz using hball
  have hdis : Pairwise (fun i j : b => Disjoint (ball (z i) (w/16/2)) (ball (z j) (w/16/2))) := by
    intro i j hij
    have hne : i.val ≠ j.val := fun h => hij (Subtype.ext h)
    have hsep : Disjoint (ball (p i) w) (ball (p j) w) :=
      ball_disjoint_ball (by simpa only [two_mul] using hs hne)
    exact hsep.mono ((hz i).trans inter_subset_left) ((hz j).trans inter_subset_left)
  have he := measureReal_iUnion_fintype (μ := volume) (f := fun i => ball (z i) (w/16/2)) hdis
    (fun _ => measurableSet_ball) (fun _ => measure_ball_lt_top.ne)
  have hg : g.card ≤ n := by simpa using g.card_le_univ
  simp only [pack_volume hm _ (by linarith only [hw] : 0 < w/16),Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,Fintype.card_coe,b,Finset.card_compl,Fintype.card_fin,
    Nat.cast_sub hg] at he
  rw [← he]
  exact (measureReal_mono (iUnion_subset fun i => (hz i).trans inter_subset_right)
    (measure_union_ne_top (measure_symmDiff_ne_top hf ha) hd)).trans (measureReal_union_le _ _)

end DrumProof.Grid.Frequency.Rough
