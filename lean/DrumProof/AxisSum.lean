-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.BallConditions
public import DrumProof.PhysicalMesh
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Mask
open Set

set_option autoImplicit false

/-- Adjacent cells agree at each interior cut, and the two exterior terms vanish. -/
theorem sum_cuts {n : ℕ} (a : ℕ → ℝ) (E M : Fin n → ℝ) (G : Fin n → ℝ → ℝ)
    (h : ∀ i, E i ≤ M i + G i (a (i.val+1)) - G i (a i.val))
    (hl : ∀ i : Fin n, i.val = 0 → G i (a 0) = 0)
    (hr : ∀ i : Fin n, i.val+1 = n → G i (a n) = 0)
    (hc : ∀ i j : Fin n, i.val+1 = j.val → G i (a (i.val+1)) = G j (a j.val)) :
    ∑ i, E i ≤ ∑ i, M i := by
  have cuts : (∑ i, G i (a (i.val+1))) = ∑ i, G i (a i.val) := by
    cases n with
    | zero => simp
    | succ n =>
      rw [Fin.sum_univ_castSucc,Fin.sum_univ_succ,Fin.val_last,Fin.val_zero,
        hr (Fin.last n) rfl,hl 0 rfl,add_zero,zero_add]
      exact Finset.sum_congr rfl fun i _ => hc i.castSucc i.succ rfl
  refine (Finset.sum_le_sum fun i _ => h i).trans_eq ?_
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,cuts,add_sub_cancel_right]

/-- Pass a bound on the open frequency interval to its right endpoint. -/
theorem close_frequency {x y : ℝ}
    (h : ∀ ω : ℝ, 0 < ω → ω < Real.pi → ω^2 * x ≤ y) : Real.pi^2 * x ≤ y := by
  have hs : Ioo 0 Real.pi ⊆ {ω : ℝ | ω^2 * x ≤ y} := fun ω hω => h ω hω.1 hω.2
  have hc : IsClosed {ω : ℝ | ω^2 * x ≤ y} := isClosed_le (by fun_prop) continuous_const
  apply closure_minimal hs hc
  rw [closure_Ioo Real.pi_pos.ne]
  exact ⟨Real.pi_pos.le,le_rfl⟩

/-- Restrict both sums to the common labels and match the indices by label. -/
theorem sum_by_labels {ι κ J : Type} [Fintype ι] [Fintype κ]
    (c : ι → J) (d : κ → J) (hc : Function.Injective c) (hd : Function.Injective d)
    (s : Set J) (hl : ∀ j ∈ s, ∃ i, c i = j) (hr : ∀ j ∈ s, ∃ i, d i = j)
    (u : ι → ℝ) (v : κ → ℝ) (hfixed : ∀ i j, c i = d j → c i ∈ s → u i = v j)
    (hx : ∀ i, c i ∉ s → u i = 0) (hy : ∀ j, d j ∉ s → v j = 0) :
    ∑ i, u i = ∑ j, v j := by
  classical
  rw [← Finset.sum_filter_of_ne (f := u) (p := fun i => c i ∈ s)
        (fun i _ hi => Classical.byContradiction fun hn => hi (hx i hn)),
      ← Finset.sum_filter_of_ne (f := v) (p := fun j => d j ∈ s)
        (fun j _ hj => Classical.byContradiction fun hn => hj (hy j hn))]
  have match_label (i : ι) (hi : i ∈ Finset.univ.filter (fun i => c i ∈ s)) :
      ∃ j, d j = c i := hr _ (Finset.mem_filter.mp hi).2
  choose f hf using match_label
  refine Finset.sum_bij f ?_ ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hf i hi).symm ▸ (Finset.mem_filter.mp hi).2⟩
  · intro i hi k hk hik
    exact hc ((hf i hi).symm.trans ((congrArg d hik).trans (hf k hk)))
  · intro j hj
    have hs := (Finset.mem_filter.mp hj).2
    obtain ⟨i,hi⟩ := hl _ hs
    have hi' : i ∈ Finset.univ.filter (fun i => c i ∈ s) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi.symm ▸ hs⟩
    exact ⟨i,hi',hd ((hf i hi').trans hi)⟩
  · exact fun i hi => hfixed i _ (hf i hi).symm (Finset.mem_filter.mp hi).2

end DrumProof.Grid.Mask
