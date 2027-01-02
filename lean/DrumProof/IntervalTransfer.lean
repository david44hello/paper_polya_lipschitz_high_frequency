-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.Rellich
public import DrumProof.Rescale
public import DrumProof.Chain
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Phase
open Real Matrix Module Set Morse
open scoped InnerProductSpace Matrix.Norms.Operator ComplexOrder

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {V : Type} [AddCommGroup V] [Module ℝ V] {b c : Boundary V}
    {n : ℕ} {l : ℝ} {P X : ℝ → Mat n} {M C : Mat n} {θ : Fin n → ℝ → ℝ}

namespace Segment
variable (J : Segment b c)

omit [CompleteSpace E] in
/-- Rescale the zero-terminal-value part of the path space. The compact operators K
and L represent the left endpoint form and the positive potential in derivative norm.
Only a comparison of the integrated forms is needed. -/
theorem of_rescaled (K L : E →L[ℝ] E) (hl : 0 < l)
    (j : LinearMap.ker J.out →ₗ[ℝ] E) (hi : Function.Injective j)
    (hact : ∀ v : LinearMap.ker J.out, ⟪scaled K L l (j v),j v⟫_ℝ ≤ l * J.action v v)
    {a : ℕ} (ha : Morse.Bound (scaled K L l) a) :
    J.IndexBound a := by
  intro W hf hw hn
  let f := j.comp (Submodule.inclusion hw)
  have hfin := LinearMap.finrank_range_of_inj (show Function.Injective f from
    hi.comp (Submodule.inclusion_injective hw))
  rw [← hfin]
  apply ha _ inferInstance
  rintro _ ⟨v,rfl⟩ hv
  have hne : v.val ≠ 0 := by
    intro hzero
    have : v = 0 := Subtype.ext hzero
    exact hv (by simp [this])
  exact (hact (Submodule.inclusion hw v)).trans_lt
    (mul_neg_of_pos_of_neg hl (hn _ v.property hne))

/-- One-interval estimate from the differential system, a kernel-to-solution map
at each interior length, and identification of the two boundary phases. No input
on the count of crossings, their multiplicities or the rate of change of angles. -/
theorem interval_transfer (K L : E →L[ℝ] E) (hl : 0 < l)
    (hk : IsCompactOperator K) (hv : IsCompactOperator L)
    (hks : ∀ x y, ⟪K x,y⟫_ℝ = ⟪x,K y⟫_ℝ) (hvs : ∀ x y, ⟪L x,y⟫_ℝ = ⟪x,L y⟫_ℝ)
    (j : LinearMap.ker J.out →ₗ[ℝ] E) (hi : Function.Injective j)
    (hact : ∀ v : LinearMap.ker J.out, ⟪scaled K L l (j v),j v⟫_ℝ ≤ l * J.action v v)
    (hker : ∀ t ∈ Ioo 0 l, ∃ f : LinearMap.ker (scaled K L t).toLinearMap →ₗ[ℝ] (Fin n → ℝ),
      Function.Injective f ∧ ∀ v, X t *ᵥ (fun i => (f v i : ℂ)) = 0)
    (he : Evolution P X M C l) (hb : Lifts P X l θ)
    (hleft : total θ 0 = b.phase)
    (hright : (∑ i, remainderAngle (θ i l)) = J.terminal.phase) :
    ∃ a, J.IndexBound a ∧ π * a + J.terminal.phase ≤
      b.phase + l * ((trace M).re + (trace C).re) := by
  obtain ⟨S,hs,hn⟩ := lifted_speed hl he hb
  rw [hleft,hright] at hn
  exact ⟨_,J.of_rescaled K L hl j hi hact (scaled_index hl hk hv hks hvs X S hs hker),hn⟩

end Segment
end DrumProof.Phase
