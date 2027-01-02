-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.SlabSum
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Barrier
open Module Grid MeasureTheory Set Real

variable {X : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    {t l ε c K A B H η x y volume budget : ℝ}

/-- The coefficient on the enlargement term and the cost per coarse cut are fixed
before η. Only the cost on the discrepancy y uses B. -/
theorem collect_slabs (ht : 0 < t) (hl : 0 ≤ l) (he : ε ≤ 1)
    (hK : 0 < K) (ha : 0 < A) (hb : 0 < B) (hh : 10 ≤ H) (hs : 6*K*t*l ≤ ε)
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (g : Slabs X t l K A B H (π*volume - c*x) (K*(x+y)) y (K*(η*x+y)) budget) :
    (c - K*ε - K*(K+2*A)*η - K*(K+2*A)/H)*x -
      (K*(1+A) + K*(K+2*A) + K+6*B)*y - budget ≤ π * (volume - finrank ℝ X) := by
  have hp : 0 < H := by linarith
  have ht₁ := g.sum ht hl hK.le ha.le hb.le
  have hout : A/H ≤ A := (div_le_iff₀ hp).mpr (by nlinarith)
  have he₁ : (A/H)*K ≤ K*(K+2*A)/H := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by nlinarith) hp.le
  have h₁ := mul_le_mul_of_nonneg_right hs (show 0 ≤ K*(x+y) by positivity)
  have h₂ := mul_le_mul_of_nonneg_right he (show 0 ≤ K*y by positivity)
  have h₃ := mul_le_mul_of_nonneg_right hout (show 0 ≤ K*y by positivity)
  have h₄ := mul_le_mul_of_nonneg_right he₁ hx
  linarith only [ht₁,h₁,h₂,h₃,h₄]

end DrumProof.Barrier

namespace DrumProof.Grid
open Barrier Real MeasureTheory Set

def irregularity {d : ℕ} (F : Set (E d)) {e : E d} (f : Frame e) (H α : ℝ)
    (hr : (longRows F f H α).Finite) :=
  discrepancy F f H α + jumps F f H α + ends F f H α hr

theorem irregularity_nonneg {d : ℕ} (F : Set (E d)) {e : E d} (f : Frame e) (H α : ℝ)
    (hr : (longRows F f H α).Finite) : 0 ≤ irregularity F f H α hr :=
  add_nonneg (add_nonneg measureReal_nonneg (Finset.sum_nonneg fun _ _ => measureReal_nonneg))
    (Finset.sum_nonneg fun _ _ => vol_nonneg _)

/-- Remaining geometric and analytic construction for the long-row comparison.
The finite trial configurations may depend on the tolerated total error δ.
The condition on A is uniform in the expansion margin η. -/
def SlabConstruction (d : ℕ) : Prop :=
  ∃ c K t₀ : ℝ, 0 < c ∧ 0 < K ∧ 0 < t₀ ∧
  ∀ t : ℝ, 0 < t → t < t₀ → t ≤ 1/250 →
  ∃ A : ℝ, 0 < A ∧ ∀ η : ℝ, 0 < η → η < 1 →
  ∃ B H₀ : ℝ, 0 < B ∧ 10 ≤ H₀ ∧ ∀ H : ℝ, H₀ ≤ H →
  ∀ α : ℝ, 0 < α → α < 1/10 → ∀ M : ℝ, 0 < M →
  ∃ D : ℝ, 0 ≤ D ∧ ∀ F : Set (E d), Drum F → Bornology.IsBounded F →
    ∀ e : E d, ‖e‖ = 1 → ∀ f : Frame e, ∀ hr : (longRows F f H α).Finite,
    ∀ Z : Set (E d), BoxUnion Z → ∀ V, Negative F Z M V → ∀ δ : ℝ, 0 < δ →
    let x := massLong F f H α
    let y := irregularity F f H α hr
    Nonempty (Slabs V t (logCost (d+2) t) K A B H
      (π*(weyl d * vol F) - c*x) (K*(x+y)) y (K*(η*x+y)) (D*vol Z + δ))

theorem coarse_of_slabs {d : ℕ} (h : SlabConstruction d) : CoarseComparison d := by
  obtain ⟨c,K,t₀,hc,hK,ht₀,h⟩ := h
  refine ⟨c/π,K/π,by positivity,by positivity,?_⟩
  intro ε he he'
  obtain ⟨t,ht,ht',ht'',hs⟩ := choose_threshold (d+2) (C := 6*K) he ht₀
  obtain ⟨A,hA,hη⟩ := h t ht ht' ht''
  refine ⟨K*(K+2*A)/π,by positivity,?_⟩
  intro η hη' hη''
  obtain ⟨B,H₀,hB,hH₀,hH⟩ := hη η hη' hη''
  refine ⟨(K*(1+A) + K*(K+2*A) + K+6*B)/π,H₀,by positivity,hH₀,?_⟩
  intro H hh α ha ha' M hm
  obtain ⟨D,hD,hF⟩ := hH H hh α ha ha' M hm
  refine ⟨D/π,by positivity,?_⟩
  intro F h₁ h₂ e h₃ f hr Z hz V hv
  have := hv.1
  have hx : 0 ≤ massLong F f H α := by
    have : 0 < H := by linarith
    unfold massLong
    positivity
  have hbound : (c-K*ε-K*(K+2*A)*η-K*(K+2*A)/H)*massLong F f H α -
      (K*(1+A) + K*(K+2*A) + K+6*B)*irregularity F f H α hr - D*vol Z ≤ π * Gap F V := by
    apply le_of_forall_pos_le_add
    intro δ hd
    obtain ⟨g⟩ := hF F h₁ h₂ e h₃ f hr Z hz V hv δ hd
    have hg := collect_slabs ht (zero_le_one.trans (logCost_ge_one _ _)) he'.le
      hK hA hB (hH₀.trans hh) hs hx (irregularity_nonneg F f H α hr) g
    unfold Gap
    linarith only [hg]
  apply le_of_mul_le_mul_left _ pi_pos
  refine le_trans (le_of_eq ?_) hbound
  unfold irregularity
  have hπ := pi_pos.ne'
  field_simp

/-- B1.2 and B1.1 for the regular transfer data from both parts of the grid. -/
theorem directional_of_constructions {d : ℕ} (hd : 2 ≤ d)
    (hl : SlabConstruction d) (hs : SectionConstruction d) :
    Potential d ∧ Directional d :=
  directional_of_sections hd (coarse_of_slabs hl) hs

end DrumProof.Grid
