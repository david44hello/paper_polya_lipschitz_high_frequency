-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.MajorityBudget
public import DrumProof.TubeMotion
public import DrumProof.GridCore
public import DrumProof.ActiveList
public import DrumProof.SectionNodes
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Mask.Prototype
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

open Frequency Columns

variable {d : ℕ} [NeZero (d-1)] {ι : Type} [Fintype ι] [DecidableEq ι]
    {F : Set (E d)} {e : E d} {f : Frame e} {H α γ ε q r A bad p t : ℝ}

/-- One constant suffices for all rows and every mask at fixed dimension
and kinetic parameter. -/
structure Rates (d : ℕ) (γ A : ℝ) where
  C : ℝ
  nonneg : 0 ≤ C
  base : π * weyl d ≤ A
  low : |lowCost (d-1)| ≤ A
  tail : tailCost (d-1) γ C ≤ A
  upper : bandPrice (d-1) ≤ A
  coreBound : ∀ {K S : Set (E (d-1))} (hK : MeasurableSet K) (hS : MeasurableSet S),
    K ⊆ S → volume S ≠ ⊤ → volume (tube K 1) ≠ ⊤ → ∀ {p : ℝ}, vol (tube K 1) ≤ p →
    ∀ Z : Set (E (d-1)), CoreApprox hS (hS.diff hK) Z γ (C*p)

theorem rates (d : ℕ) (hd : 2 ≤ d) (hg : 0 < γ) (hg' : γ ≤ 1) :
    ∃ A : ℝ, 0 < A ∧ Nonempty (Rates d γ A) := by
  obtain ⟨C,hC,hu⟩ := uniform_core (d-1) (by omega) hg hg'
  let A := max (max (π * weyl d) |lowCost (d-1)|)
    (max (tailCost (d-1) γ C) (bandPrice (d-1)))
  have h₁ : π * weyl d ≤ A := (le_max_left _ _).trans (le_max_left _ _)
  exact ⟨A,(mul_pos pi_pos (weyl_pos d)).trans_le h₁,⟨⟨C,hC,h₁,
    (le_max_right _ _).trans (le_max_left _ _),
    (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _),hu⟩⟩⟩

/-- The actual masked section estimates at one regular height, for any
finite nodal subspace of the smooth domain and any upper frequency cutoff. -/
def atHeight (a : Prototype d α H γ ε q r) (g : Rates d γ A)
    (b : ActiveCells F f ι H α) (J : ℝ) (h : HeightControl F f H t p)
    (cells : Finset ι) (hb : (cells.card : ℝ) ≤ bad)
    (hc : ∀ i ∉ cells, t ∈ active F f H (1/2) (b.cell i))
    (nodes : Submodule ℝ (sectionSpace (enlarged_open (f := f) (H := H) (t := t)
      b.openSet).measurableSet)) [FiniteDimensional ℝ nodes]
    (hn : nodes ≤ core _) :
    Inputs (a.list b) (enlarged_open (f := f) (H := H) (t := t) b.openSet).measurableSet ε q r A
      (2*α*H^(d-1)) (π*weyl d*vol (sectionAt F f t)) bad p := by
  let S := enlarged F f H t
  let K := majorityWindow F f H t
  have ho : IsOpen S := enlarged_open b.openSet
  have hk : IsOpen K := majority_open
  have hks : K ⊆ S := subset_union_right
  have hm := tube_motion h.finite hk (measure_ne_top_of_subset hks h.finite)
    h.tubeFinite h.tubeSmall h.extra
  rw [show 4*(p/4) = p by ring] at hm
  have hp : 0 ≤ p := by linarith only [(vol_nonneg _).trans h.extra]
  have hz : volume (S \ K) ≠ ⊤ := measure_ne_top_of_subset sdiff_subset h.finite
  have he : vol (S \ K) ≤ p := by
    have hx := h.extra
    change vol (S ∆ K) ≤ _ at hx
    rw [symmDiff_def,sdiff_eq_empty.mpr hks,union_empty] at hx
    linarith
  have hv : π*weyl (d-1+1)*vol S ≤ π*weyl d*vol (sectionAt F f t) + A*p := by
    have hd : 1 ≤ d-1 := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
    rw [show d-1+1 = d by omega]
    have hh : vol S ≤ vol (sectionAt F f t) + p := h.bulk.trans (by linarith)
    linarith only [mul_le_mul_of_nonneg_left hh (mul_pos pi_pos (weyl_pos d)).le,
      mul_le_mul_of_nonneg_right g.base hp]
  have hi := g.coreBound hk.measurableSet ho.measurableSet hks h.finite h.tubeFinite
    (h.tubeSmall.trans (show p/4 ≤ p by linarith)) ((a.list b).exceptional (S \ K))
  exact a.inputs b J ho h.finite hz he g.low hv cells hb
    (fun i hi => (majority_in (hc i hi)).trans hks) nodes hn hm g.upper
    (a.tail_of_core b ho h.finite _ hz he g.nonneg g.tail hi)

end DrumProof.Grid.Mask.Prototype
