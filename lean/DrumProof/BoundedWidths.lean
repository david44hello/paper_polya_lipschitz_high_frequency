-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.BallConditions
public import DrumProof.LowDifference
import Mathlib.Tactic

set_option autoImplicit false

@[expose] public noncomputable section
namespace DrumProof.Grid.Mask.Partition
open Set MeasureTheory Real Filter
open Frequency

variable {d : ℕ} {F : Set (E d)} {e : E d} {f : Frame e} {I : Index d → Set ℝ}
    {H α : ℝ} {p : ℝ → ℝ} {V : Submodule ℝ (E d → ℝ)}
    (w : Partition F f I H α p V)

/-- Each cell that can incur an error lies in the radius-`R` window enlarged
by one on each side, regardless of how far the partition extends. -/
theorem bounded_widths {R : ℝ} (hr : 0 ≤ R) (hw : ∀ j < w.n, w.width j ≤ 1)
    (E M : Fin w.n → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ j, E j ≤ M j + w.width j * c)
    (hz : ∀ j, (w.a (j.val+1) ≤ -R ∨ R ≤ w.a j.val) → E j ≤ M j) :
    ∑ j, E j ≤ ∑ j, M j + 2*(R+1)*c := by
  let g := (Ioc (-(R+1)) (R+1)).indicator (fun _ => c)
  have hi : Integrable g :=
    (integrableOn_const (by simp : volume (Ioc (-(R+1)) (R+1)) ≠ ⊤)
      (C := c)).integrable_indicator measurableSet_Ioc
  have hg (t : ℝ) : 0 ≤ g t := indicator_nonneg (fun _ _ => hc) t
  have hcell (j : Fin w.n) :
      E j ≤ M j + ∫ t in w.a j..w.a (j.val+1), g t := by
    have hs := (w.step j j.isLt).le
    rw [intervalIntegral.integral_of_le hs]
    by_cases hj : w.a (j.val+1) ≤ -R ∨ R ≤ w.a j.val
    · exact (hz j hj).trans (le_add_of_nonneg_right
        (setIntegral_nonneg measurableSet_Ioc fun t _ => hg t))
    obtain ⟨hl,hu⟩ := not_or.mp hj
    have hd := hw j j.isLt
    unfold width at hd
    have hsub : Ioc (w.a j) (w.a (j.val+1)) ⊆ Ioc (-(R+1)) (R+1) :=
      Ioc_subset_Ioc (by linarith only [hl,hd]) (by linarith only [hu,hd])
    unfold g
    rw [setIntegral_indicator measurableSet_Ioc,inter_eq_left.mpr hsub,
      setIntegral_const,Real.volume_real_Ioc_of_le hs,smul_eq_mul]
    exact h j
  have ha : MonotoneOn w.a (Iic w.n) := (strictMonoOn_Iic_of_lt_succ w.step).monotoneOn
  have hle : w.a 0 ≤ w.a w.n := ha (Nat.zero_le _) (le_refl w.n) (Nat.zero_le _)
  refine (Finset.sum_le_sum (s := Finset.univ) (fun j _ => hcell j)).trans ?_
  rw [Finset.sum_add_distrib,
    Fin.sum_univ_eq_sum_range (fun j => ∫ t in w.a j..w.a (j+1), g t),
    intervalIntegral.sum_integral_adjacent_intervals (a := w.a) (n := w.n)
      (fun _ _ => hi.intervalIntegrable),intervalIntegral.integral_of_le hle]
  apply add_le_add le_rfl
  refine (setIntegral_le_integral hi (Eventually.of_forall hg)).trans_eq ?_
  unfold g
  rw [integral_indicator measurableSet_Ioc,setIntegral_const,
    Real.volume_real_Ioc_of_le (by linarith only [hr] : -(R+1) ≤ R+1),smul_eq_mul]
  ring

end DrumProof.Grid.Mask.Partition
