-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.ConeTarget
public import DrumProof.LocalAverageRoots
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set Filter
open scoped Topology

set_option autoImplicit false

namespace Cone

/-- Each positive superlevel set is compact and misses the shell `kin x = 1`.
Local convergence therefore gives a common tail bound on the superlevel
sets of any finite family of previously selected terms. -/
theorem select_mean {m : ℕ} {f : ℕ → E m → ℝ}
    (hn : ∀ i x, 0 ≤ f i x) (hb : ∀ i x, f i x ≤ 2)
    (hc : ∀ i, Continuous (f i)) (ht : ∀ i, Tendsto (f i) (cocompact (E m)) (𝓝 0))
    (hz : ∀ i x, kin x = 1 → f i x = 0)
    (hlim : ∀ x, kin x ≠ 1 → Tendsto (fun p : ℕ × E m => f p.1 p.2) (atTop ×ˢ 𝓝 x) (𝓝 0))
    {δ : ℝ} (hd : 0 < δ) :
    ∃ s : Finset ℕ, 0 < s.card ∧ ∀ x, (∑ i ∈ s, f i x) ≤ δ*s.card := by
  refine Local.average_uniform hn hb ?_ hd
  intro a ha s
  have hall : ∀ᶠ k in atTop, ∀ j ∈ s, j < k ∧ ∀ x, a ≤ f j x → f k x ≤ a := by
    refine (eventually_all_finset s).mpr ?_
    intro j _
    have hK : IsCompact {x | a ≤ f j x} := by
      obtain ⟨K,hK,hsub⟩ := mem_cocompact'.mp ((ht j) (Iio_mem_nhds ha))
      exact hK.of_isClosed_subset (isClosed_le continuous_const (hc j))
        fun x hx => hsub (not_lt_of_ge hx)
    have hsmall : ∀ᶠ p : ℕ × E m in atTop ×ˢ 𝓝ˢ {x | a ≤ f j x}, f p.1 p.2 ≤ a := by
      refine hK.mem_prod_nhdsSet_of_forall ?_
      intro x hx
      have hne : kin x ≠ 1 := fun h => ha.not_ge (le_trans hx (hz j x h).le)
      exact (hlim x hne) (Iic_mem_nhds ha)
    refine (eventually_gt_atTop j).and ?_
    exact hsmall.curry.mono fun _ hk => hk.self_of_nhdsSet
  obtain ⟨k,hk⟩ := hall.exists
  exact ⟨k,fun hmem => (hk k hmem).1.false,fun j hj => (hk j hj).2⟩

end Cone

end DrumProof.Grid.Frequency
