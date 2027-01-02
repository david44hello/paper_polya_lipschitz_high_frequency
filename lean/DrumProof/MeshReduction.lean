-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.SectionFamily
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid
open Module Phase MeasureTheory Set Real
open scoped ENNReal

/-- Remaining construction in Section B6. A is fixed before the endpoint threshold.
The budget for the local potential is proportional to its volume. This is an input
to the reduction, including the physical realization of the interval data. -/
def SectionConstruction (d : ℕ) : Prop :=
  ∃ ε q₀ : ℝ, 0 < ε ∧ ε ≤ 1/8 ∧ 0 < q₀ ∧ q₀ ≤ 1/2 ∧
    ∀ q r γ : ℝ, 0 < q → q ≤ q₀ → 12*ε^2*q ≤ penalty ε/2 →
    0 < r → r < q/4 → 0 < γ → γ < 1/8 →
    ∃ H₀ : ℝ, 10 ≤ H₀ ∧ ∀ H : ℝ, H₀ ≤ H →
    ∃ α₀ A : ℝ, 0 < α₀ ∧ 0 < A ∧ ∀ α : ℝ, 0 < α → α ≤ α₀ → α < 1/10 →
    ∃ B : ℝ, 0 < B ∧ ∀ M : ℝ, 0 < M → ∃ D : ℝ, 0 ≤ D ∧
      ∀ F : Set (E d), Drum F → Bornology.IsBounded F → ∀ e : E d, ‖e‖ = 1 →
        ∀ f : Frame e, ∀ I, Activation F f H α I → finiteIntervals I →
        ∀ Z : Set (E d), BoxUnion Z → ∀ V, Negative F Z M V →
          Nonempty (Subdivision F f I H α ε q r γ (3*M) A B (D*vol Z) V)

theorem finite_of_sections {d : ℕ} (h : SectionConstruction d) : FiniteMaskedSpeed d := by
  obtain ⟨ε,q₀,he,he',hq₀,hq₀',h⟩ := h
  refine ⟨ε,q₀,he,hq₀,?_⟩
  intro q r γ hq hle hb hr hr' hg hg'
  obtain ⟨H₀,hH₀,hH⟩ := h q r γ hq hle hb hr hr' hg hg'
  refine ⟨H₀,hH₀,?_⟩
  intro H hh
  have hh' : 0 < H := by linarith
  obtain ⟨α₀,A,ha₀,hA,ha⟩ := hH H hh
  refine ⟨α₀,11*A,ha₀,by positivity,?_⟩
  intro α hα hα₀ hα'
  obtain ⟨B,hB,hM⟩ := ha α hα hα₀ hα'
  refine ⟨13*A*B+1,by positivity,?_⟩
  intro M hm
  obtain ⟨D,hD,hF⟩ := hM M hm
  refine ⟨D,hD,?_⟩
  intro F ho hf e he f I hi hs Z hz V hv
  have ht := transverse_nn hf.measure_lt_top.ne e
  by_cases hn : F.Nonempty
  · have h₀ : Drum F := ⟨ho,hn,hf.measure_lt_top.ne⟩
    obtain ⟨m⟩ := hF F h₀ hf e he f I hi hs Z hz V hv
    have := hv.1
    have h₁ := (m.toMesh he' hg hg'.le).count h₀ hf he hh' hα hi he' (hle.trans hq₀') hr'.le hg hg'.le
      (by positivity) hA.le
    unfold Gap
    linarith only [h₁,ht,mul_nonneg (show 0 ≤ 13*A*B by positivity)
      (duration_nonneg (partialTimes F f H I))]
  have hI : ∀ j, I j = ∅ := by
    intro j
    apply eq_empty_of_forall_notMem
    intro t hx
    obtain ⟨_,_,hs⟩ := active_witness hh' hα (hi.subset j hx)
    exact hn ⟨_,hs⟩
  have hz' : duration I = 0 := by simp [duration,hI]
  have h₀ : 0 ≤ Gap F V := by
    rw [not_nonempty_iff_eq_empty.mp hn] at hv ⊢
    rw [negative_empty hv,Gap,finrank_bot,Nat.cast_zero,sub_zero]
    exact mul_nonneg (weyl_pos d).le (vol_nonneg _)
  rw [hz',mul_zero]
  have hd := mul_nonneg hD (vol_nonneg Z)
  have ht' := mul_nonneg (show 0 ≤ 13*A*B+1 by positivity) ht
  have hp := mul_nonneg (show 0 ≤ 13*A*B+1 by positivity) (duration_nonneg (partialTimes F f H I))
  linarith only [hd,ht',hp,mul_nonneg pi_pos.le h₀]

theorem directional_of_sections {d : ℕ} (hd : 2 ≤ d)
    (hl : CoarseComparison d) (hs : SectionConstruction d) : Potential d ∧ Directional d :=
  directional_of_finite hd hl (finite_of_sections hs)

end DrumProof.Grid
