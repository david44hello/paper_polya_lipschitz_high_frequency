-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.MorseSpace
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Phase.Morse
open Set Filter Module
open scoped Topology InnerProductSpace

/-- Pass to a possible first failure from the left, then continue to its right. -/
private theorem induction_right {l : ℝ} {P : ℝ → Prop} (hl : 0 ≤ l) (start : P 0)
    (left : ∀ x ∈ Ioc 0 l, (∀ s ∈ Ico 0 x, P s) → P x)
    (right : ∀ x ∈ Ico 0 l, P x → ∀ᶠ s in 𝓝[>] x, P s) : P l := by
  by_contra hn
  let S := {s ∈ Icc 0 l | ¬P s}
  have hS : l ∈ S := ⟨right_mem_Icc.mpr hl,hn⟩
  have hne : S.Nonempty := ⟨_,hS⟩
  have hb : BddBelow S := ⟨0,fun _ hs => hs.1.1⟩
  let x := sInf S
  have h₀ : 0 ≤ x := le_csInf hne fun _ hs => hs.1.1
  have h₁ : x ≤ l := csInf_le hb hS
  have hₓ : P x := by
    rcases h₀.eq_or_lt with he|hp
    · rwa [← he]
    refine left x ⟨hp,h₁⟩ ?_
    intro s hs
    by_contra h
    exact hs.2.not_ge (csInf_le hb (show s ∈ S from ⟨⟨hs.1,hs.2.le.trans h₁⟩,h⟩))
  have hx : x < l := lt_of_le_of_ne h₁ (fun he => hn (he ▸ hₓ))
  obtain ⟨y,hy,he⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hx).mp (right x ⟨h₀,hx⟩ hₓ)
  obtain ⟨s,hs,hs'⟩ := exists_lt_of_csInf_lt hne hy
  have hle : x ≤ s := csInf_le hb hs
  exact hs.2 (hle.eq_or_lt.elim (fun e => e ▸ hₓ) (fun h => he ⟨h,hs'⟩))

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def before (S : Finset ℝ) (k : ℝ → ℕ) (x : ℝ) :=
  ∑ s ∈ S.filter (· < x), k s

theorem before_mono (S : Finset ℝ) (k : ℝ → ℕ) : Monotone (before S k) := by
  intro x y h
  refine Finset.sum_le_sum_of_subset ?_
  intro s hs
  obtain ⟨hs,hs'⟩ := Finset.mem_filter.mp hs
  exact Finset.mem_filter.mpr ⟨hs,lt_of_lt_of_le hs' h⟩

theorem before_step {S : Finset ℝ} {k : ℝ → ℕ} {x y : ℝ} (h : x < y)
    (hs : 0 < k x → x ∈ S) : before S k x + k x ≤ before S k y := by
  by_cases hz : k x = 0
  · rw [hz,add_zero]
    exact before_mono S k h.le
  have hm := hs (Nat.pos_of_ne_zero hz)
  have hl : insert x (S.filter (· < x)) ⊆ S.filter (· < y) := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl|ht
    · exact Finset.mem_filter.mpr ⟨hm,h⟩
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨h₁,h₂.trans h⟩
  have hi := Finset.sum_le_sum_of_subset (f := k) hl
  rw [Finset.sum_insert (by simp),add_comm] at hi
  exact hi

/-- Each singular time can add at most its nullity to the negative index.
The time at the right endpoint is excluded, even if it is singular. -/
theorem count_by_nullity {l : ℝ} (hl : 0 < l) (T : ℝ → E →L[ℝ] E)
    (S : Finset ℝ) (k : ℝ → ℕ)
    (hS : ∀ t ∈ Ico 0 l, 0 < k t → t ∈ S)
    (hstart : Bound (T 0) 0)
    (hpersist : ∀ t ∈ Ioc 0 l, ∀ U : Submodule ℝ E, FiniteDimensional ℝ U →
      Negative (T t) U → ∀ᶠ s in 𝓝 t, Negative (T s) U)
    (hstep : ∀ t ∈ Ico 0 l, ∀ a, Bound (T t) a → ∀ᶠ s in 𝓝 t, Bound (T s) (a + k t)) :
    Bound (T l) (∑ t ∈ S, k t) := by
  have h : Bound (T l) (before S k l) := by
    apply induction_right (P := fun x => Bound (T x) (before S k x)) hl.le
    · exact fun U hf hn => (hstart U hf hn).trans (Nat.zero_le _)
    · intro t ht ih U hf hn
      obtain ⟨s,hs,hn'⟩ := ((show ∀ᶠ s in 𝓝[<] t, s ∈ Ioo 0 t from Ioo_mem_nhdsLT ht.1).and
        ((hpersist t ht U hf hn).filter_mono nhdsWithin_le_nhds)).exists
      exact (ih s ⟨hs.1.le,hs.2⟩ U hf hn').trans (before_mono S k hs.2.le)
    intro t ht ih
    filter_upwards [self_mem_nhdsWithin,(hstep t ht _ ih).filter_mono nhdsWithin_le_nhds]
      with s hs hh
    exact fun U hf hn => (hh U hf hn).trans (before_step hs (hS t ht))
  exact fun U hf hn => (h U hf hn).trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))

end DrumProof.Phase.Morse
