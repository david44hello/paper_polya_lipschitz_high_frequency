-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.RowStripVolume
public import DrumProof.SmoothWallCut
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

set_option autoImplicit false

variable {n : ℕ} {H l : ℝ}

private def stripLower (H : ℝ) (p : Row n) : Fin (n+1) → ℝ :=
  Fin.cons (α := fun _ => ℝ) (sInf p.2 - 1) (fun i => H * p.1 i.succ - 1)

private def stripWidth (H : ℝ) (n : ℕ) : Fin (n+1) → ℝ :=
  Fin.cons (α := fun _ => ℝ) 3 (fun _ => 2 * H)

private def stripBox (H : ℝ) (p : Row n) : Set (E (n+1)) :=
  {x | ∀ i, x i ∈ Ioo (stripLower H p i) (stripLower H p i + stripWidth H n i)}

private theorem stripBox_bounded (H : ℝ) (p : Row n) :
    Bornology.IsBounded (stripBox H p) := by
  have hc : Continuous (@WithLp.toLp 2 (Fin (n+1) → ℝ)) :=
    PiLp.continuous_toLp 2 (fun _ : Fin (n+1) => ℝ)
  have hk : IsCompact (Icc (stripLower H p) (stripLower H p + stripWidth H n)) :=
    isCompact_Icc
  refine (hk.image hc).isBounded.subset fun x hx => ?_
  exact ⟨x.ofLp, ⟨fun i => (hx i).1.le, fun i => (hx i).2.le⟩, rfl⟩

private theorem stripBox_volume (hH : 0 < H) (p : Row n) :
    volume.real (stripBox H p) = 3 * 2^n * H^n := by
  let I := fun i => Ioo (stripLower H p i) (stripLower H p i + stripWidth H n i)
  have hi : MeasurableSet (Set.pi univ I) :=
    MeasurableSet.pi Set.countable_univ (fun i _ => measurableSet_Ioo)
  have he : stripBox H p = WithLp.ofLp ⁻¹' (Set.pi univ I) := by
    ext x
    simp [stripBox, I, Set.mem_pi]
  have hm (i) : volume (I i) = ENNReal.ofReal (stripWidth H n i) := by
    unfold I
    rw [Real.volume_Ioo, add_sub_cancel_left]
  rw [Measure.real, he, (PiLp.volume_preserving_ofLp (Fin (n+1))).measure_preimage
    hi.nullMeasurableSet, volume_pi_pi, Fin.prod_univ_succ]
  simp [hm, stripWidth, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hH.le, mul_pow, mul_assoc]

private theorem stripBox_cover (hH : 10 ≤ H) (hl : l ≤ 1) (s : Finset (Row n)) :
    thickening 1 (rowStrip H l s) ⊆ ⋃ p ∈ s, stripBox H p := by
  intro x hx
  obtain ⟨v, hv, hd⟩ := mem_thickening_iff.mp hx
  obtain ⟨p, hp, ⟨y,z⟩, ⟨hy,hz⟩, rfl⟩ := mem_iUnion₂.mp hv
  change y ∈ Ioo (sInf p.2) (sInf p.2 + l) at hy
  change z ∈ baseCube H p at hz
  refine mem_iUnion₂.mpr ⟨p, hp, ?_⟩
  intro i
  have hi := (PiLp.dist_apply_le x ((firstFrame n).point (y,z)) i).trans_lt hd
  rw [Real.dist_eq, abs_lt] at hi
  cases i using Fin.cases with
  | zero =>
    rw [firstFrame_point_zero] at hi
    simp only [stripLower, stripWidth, Fin.cons_zero, mem_Ioo]
    constructor <;> linarith only [hi.1, hi.2, hy.1, hy.2, hl]
  | succ i =>
    rw [firstFrame_point_succ] at hi
    have hb : H * p.1 i.succ < z i ∧ z i < H * (p.1 i.succ + 1) := hz i
    simp only [stripLower, stripWidth, Fin.cons_succ, mem_Ioo]
    constructor <;> linarith only [hi.1, hi.2, hb.1, hb.2, hH]

/-- A unit neighborhood of the short strips costs at most a fixed multiple
of the sum of their transverse base volumes. -/
theorem rowStrip_neighborhood (n : ℕ) :
    ∃ L : ℝ, 0 < L ∧ ∀ {H l : ℝ}, 10 ≤ H → 0 < l → l ≤ 1 →
      ∀ s : Finset (Row n), Bornology.IsBounded (rowStrip H l s) ∧
        vol (thickening 1 (rowStrip H l s)) ≤ L * boxCost H s := by
  refine ⟨3 * 2^n, by positivity, ?_⟩
  intro H l hH _ hl s
  have hpos : 0 < H := by linarith
  have hs := stripBox_cover hH hl s
  have hb : Bornology.IsBounded (⋃ p ∈ s, stripBox H p) :=
    (Bornology.isBounded_biUnion_finset s).mpr fun p _ => stripBox_bounded H p
  refine ⟨hb.subset ((self_subset_thickening (by norm_num : (0:ℝ) < 1) _).trans hs), ?_⟩
  refine (measureReal_mono (μ := volume) hs hb.measure_lt_top.ne).trans ?_
  refine (measureReal_biUnion_finset_le (μ := volume) s _).trans ?_
  simp only [stripBox_volume hpos, Finset.sum_const, nsmul_eq_mul, boxCost]
  exact le_of_eq (by ring)

end DrumProof.Grid.Frequency
