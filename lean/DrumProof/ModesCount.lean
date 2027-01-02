-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.WallRank
public import DrumProof.Variational
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Module
open scoped ENNReal

/-- Dropping the nonnegative wall penalty bounds the strict mode count
by the closed Dirichlet count at the same energy. -/
theorem modes_count_le {m : ℕ} {D : Set (E m)} {hD : MeasurableSet D}
    {σ : Measure (E m)} [IsFiniteMeasure σ] (hm : 1 ≤ m) (ho : IsOpen D)
    (hf : volume D ≠ ⊤) (w : WallSpectrum hD σ) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    (Finset.univ.filter fun i => w.modes.v i < r).card ≤ count D r := by
  apply (wall_rank_iff hf w hr hr').mpr
  intro V _ hV he
  cases hN : finrank ℝ V with
  | zero => exact Nat.zero_le _
  | succ n =>
    obtain ⟨u,hu,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (show V ≠ ⊥ by rintro rfl; simp at hN)
    obtain ⟨x,hx⟩ := Function.ne_iff.mp hn
    have hne : D.Nonempty := ⟨x,(hV hu).2.2 (subset_tsupport _ (Function.mem_support.mpr hx))⟩
    have hd : Drum D := ⟨ho,hne,hf⟩
    apply (le_count_iff_eig_le hm hd.finiteOpen (Nat.succ_pos n)).mpr
    change sInf (dirichletUpperBounds D n) ≤ r
    refine csInf_le ⟨0,?_⟩ ⟨V,hV,hN,?_⟩
    · rintro c ⟨W,hW,hM,hc⟩
      obtain ⟨v,hv,hv'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (show W ≠ ⊥ by rintro rfl; simp at hM)
      have hp : 0 ≤ energy v := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      exact nonneg_of_mul_nonneg_left (hp.trans (hc v hv)) (mass_positive (hW hv) hv')
    · intro v hv
      by_cases hz : v = 0
      · subst v
        simp [energy,gradSq,pd,DrumProof.mass]
      have hp : 0 ≤ ∫ y, v y ^ 2 ∂σ := integral_nonneg fun _ => sq_nonneg _
      exact (le_add_of_nonneg_right hp).trans (he v hv hz).le

end DrumProof.Grid.Frequency
