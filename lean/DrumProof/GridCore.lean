-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.GridPacket
public import DrumProof.BandPerimeter
public import DrumProof.ExteriorIndex
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Mask.Prototype
open Frequency Set MeasureTheory Real Columns
open scoped ENNReal InnerProductSpace symmDiff

variable {d : ℕ} [NeZero (d-1)] {ι : Type} [Fintype ι] [DecidableEq ι]
    {F : Set (E d)} {e : E d} {f : Frame e} {H α : ℝ}
    {S K Z : Set (E (d-1))} {γ ε q r A C bulk bad p : ℝ}
    (a : Prototype d α H γ ε q r) (b : ActiveCells F f ι H α)

def tailCost (m : ℕ) (γ C : ℝ) := |lowCost m| + C + (72/γ)*(π*weyl (m+1))

omit [DecidableEq ι] in
theorem tail_of_core (ho : IsOpen S) (hf : volume S ≠ ⊤)
    (hZ : MeasurableSet Z) (hz : volume Z ≠ ⊤)
    (he : vol Z ≤ p) (hc : 0 ≤ C) (ha : tailCost (d-1) γ C ≤ A)
    (hi : CoreApprox ho.measurableSet hZ ((a.list b).exceptional Z) γ (C*p)) :
    (∫ t in Ioi (0:ℝ), (shifted (core ho.measurableSet)
      (sectionForm γ ((a.list b).exceptional Z)) (rawOperator ho.measurableSet) t : ℝ)) ≤
      A * (p + 2*α*H^(d-1)*Fintype.card ι) := by
  let w := a.list b
  obtain ⟨hz',hv⟩ := w.exceptional_bound hz
  have h := integrated_index ho.measurableSet hZ hf hz' subset_union_left
    a.scale.kinetic a.scale.kineticSmall hi
  apply h.trans
  let x := 2*α*H^(d-1)*Fintype.card ι
  have hx : 0 ≤ x := by
    have := a.scale.threshold
    have := a.side
    unfold x; positivity
  have hp := (vol_nonneg Z).trans he
  have h₁ : lowCost (d-1)*vol (w.exceptional Z) ≤ |lowCost (d-1)| * (p+x) :=
    mul_le_mul (le_abs_self _) (hv.trans (add_le_add he le_rfl)) (vol_nonneg _) (abs_nonneg _)
  have h₂ : 0 ≤ (72/γ)*(π*weyl (d-1+1)) :=
    mul_nonneg (div_nonneg (by norm_num) a.scale.kinetic.le)
      (mul_nonneg pi_pos.le (weyl_pos _).le)
  change _ ≤ A*(p+x)
  apply le_trans _ (mul_le_mul_of_nonneg_right ha (add_nonneg hp hx))
  unfold tailCost
  linarith only [h₁,mul_nonneg hc hx,
    mul_le_mul_of_nonneg_left (he.trans (le_add_of_nonneg_right hx)) h₂]

/-- On a section S with core K, only the exterior approximation on K is
needed in addition to the geometric and nodal inputs listed here. -/
def fromCore (J : ℝ) (ho : IsOpen S) (hf : volume S ≠ ⊤)
    (hk : IsOpen K) (hks : K ⊆ S) (hp : FinitePerimeter K)
    (he : vol (S ∆ K) ≤ p) (hper : perimeter K ≤ p)
    (hc : 0 ≤ C) (ha : tailCost (d-1) γ C ≤ A) (hprice : bandPrice (d-1) ≤ A)
    (hv : π*weyl (d-1+1)*vol S ≤ bulk + A*p)
    (cells : Finset ι) (hb : (cells.card : ℝ) ≤ bad)
    (hfull : ∀ i ∉ cells, cube H (b.cell i) ⊆ S)
    (nodes : Submodule ℝ (sectionSpace ho.measurableSet)) [FiniteDimensional ℝ nodes]
    (hn : nodes ≤ core ho.measurableSet)
    (hi : CoreApprox ho.measurableSet (ho.measurableSet.diff hk.measurableSet)
      ((a.list b).exceptional (S \ K)) γ (C*p)) :
    Inputs (a.list b) ho.measurableSet ε q r A (2*α*H^(d-1)) bulk bad p := by
  have hm := motion_of_core hf hk (measure_ne_top_of_subset hks hf) hp hper he
  have hs : vol (S \ K) ≤ p := by
    rwa [symmDiff_def,sdiff_eq_empty.mpr hks,union_empty] at he
  have hz : volume (S \ K) ≠ ⊤ := measure_ne_top_of_subset sdiff_subset hf
  have hl : |lowCost (d-1)| ≤ A := by
    have hh : 0 ≤ (72/γ)*(π*weyl (d-1+1)) :=
      mul_nonneg (div_nonneg (by norm_num) a.scale.kinetic.le)
        (mul_nonneg pi_pos.le (weyl_pos _).le)
    unfold tailCost at ha
    linarith
  exact a.inputs b J ho hf hz hs hl hv cells hb hfull nodes hn hm hprice
    (a.tail_of_core b ho hf _ hz hs hc ha hi)

end DrumProof.Grid.Mask.Prototype
