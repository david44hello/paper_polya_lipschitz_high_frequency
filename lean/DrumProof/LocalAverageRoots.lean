-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.LocalWindow
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set Filter Metric
open scoped Topology

set_option autoImplicit false

namespace Local

/-- At each point at most one selected term can exceed the threshold. -/
theorem average_uniform {X : Type} {f : ℕ → X → ℝ}
    (hn : ∀ j x, 0 ≤ f j x) (hb : ∀ j x, f j x ≤ 2)
    (hd : ∀ a : ℝ, 0 < a → ∀ s : Finset ℕ, ∃ k : ℕ, k ∉ s ∧
      ∀ j ∈ s, ∀ x, a ≤ f j x → f k x ≤ a)
    {η : ℝ} (he : 0 < η) :
    ∃ s : Finset ℕ, 0 < s.card ∧ ∀ x, (∑ j ∈ s, f j x) ≤ η*s.card := by
  let a := η/2
  have ha : 0 < a := half_pos he
  have select (n : ℕ) : ∃ s : Finset ℕ, s.card = n ∧
      ∀ x, (∑ j ∈ s, f j x) ∈ Icc 0 (2 + n*a) := by
    induction n with
    | zero => exact ⟨∅,rfl,fun x => by simp⟩
    | succ n ih =>
      obtain ⟨s,hs,hsum⟩ := ih
      obtain ⟨k,hk,hsmall⟩ := hd a ha s
      refine ⟨insert k s,by rw [Finset.card_insert_of_notMem hk,hs],?_⟩
      intro x
      rw [Finset.sum_insert hk,Nat.cast_succ]
      refine ⟨add_nonneg (hn k x) (hsum x).1,?_⟩
      by_cases h : ∃ j ∈ s, a ≤ f j x
      · obtain ⟨j,hj,hx⟩ := h
        linarith only [hsmall j hj x hx,(hsum x).2]
      have hle : (∑ j ∈ s, f j x) ≤ n*a := by
        rw [← hs,← nsmul_eq_mul]
        exact s.sum_le_card_nsmul _ _ fun j hj =>
          (lt_of_not_ge fun hx => h ⟨j,hj,hx⟩).le
      linarith only [hb k x,hle,ha]
  obtain ⟨n,hN⟩ := exists_nat_gt (2/a)
  have hp : 0 < (n : ℝ) := lt_trans (by positivity) hN
  obtain ⟨s,hs,hsum⟩ := select n
  refine ⟨s,by rw [hs]; exact Nat.cast_pos.mp hp,?_⟩
  intro x
  rw [hs]
  refine (hsum x).2.trans ?_
  have h₁ := (div_lt_iff₀ ha).mp hN
  dsimp only [a] at h₁ ⊢
  linarith only [h₁]

/-- Each positive superlevel set is compact and stays uniformly away from
the zeros of `h`, so all sufficiently late terms are small there. -/
theorem average_uniform_of_tendsto {X : Type} [TopologicalSpace X]
    {f : ℕ → X → ℝ} {h : X → ℝ}
    (hn : ∀ j x, 0 ≤ f j x) (hb : ∀ j x, f j x ≤ 2)
    (hc : ∀ j, Continuous (f j)) (hi : ∀ j, Tendsto (f j) (cocompact X) (𝓝 0))
    (hh : Continuous h) (hz : ∀ j x, h x = 0 → f j x = 0)
    (hu : ∀ δ : ℝ, 0 < δ → TendstoUniformlyOn f (fun _ => 0) atTop {x | δ ≤ |h x|})
    {η : ℝ} (he : 0 < η) :
    ∃ s : Finset ℕ, 0 < s.card ∧ ∀ x, (∑ j ∈ s, f j x) ≤ η*s.card := by
  refine average_uniform hn hb ?_ he
  intro a ha s
  have hall : ∀ᶠ k in atTop, ∀ j ∈ s, j < k ∧ ∀ x, a ≤ f j x → f k x ≤ a := by
    refine (eventually_all_finset s).mpr ?_
    intro j _
    have hK : IsCompact {x | a ≤ f j x} := by
      obtain ⟨K,hK,hsub⟩ := mem_cocompact'.mp ((hi j) (Iio_mem_nhds ha))
      exact hK.of_isClosed_subset (isClosed_le continuous_const (hc j))
        fun x hx => hsub (not_lt_of_ge hx)
    have hpos : ∀ x ∈ {x | a ≤ f j x}, 0 < |h x| :=
      fun x hx => abs_pos.mpr fun h₀ => ha.not_ge (le_trans hx (hz j x h₀).le)
    obtain ⟨δ,hδ,hd⟩ := hK.exists_forall_le' hh.abs.continuousOn hpos
    refine (eventually_gt_atTop j).and ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hu δ hδ) a ha] with k hk x hx
    have hlt := hk x (hd x hx)
    simpa only [dist_zero_left,Real.norm_eq_abs,abs_of_nonneg (hn k x)] using hlt.le
  obtain ⟨k,hk⟩ := hall.exists
  exact ⟨k,fun hmem => (hk k hmem).1.false,fun j hj => (hk j hj).2⟩

end Local

end DrumProof.Grid.Frequency
