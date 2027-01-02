-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.TrialGlue
public import DrumProof.WallPenaltyPrice
public import DrumProof.FreeChordPrice
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

open Phase.Channel Module

variable {d : ℕ} {F Z : Set (E d)} {e : E d} {f : Frame e}
    {V : Submodule ℝ (E d → ℝ)} {γ b M J R τ δ l s : ℝ}
    {ν : Measure (E (d-1))} [IsFiniteMeasure ν]

theorem interpolation_size [FiniteDimensional ℝ V]
    (hv : V ≤ testFunctions F) (L : Mask.Coordinates V) (R : ℝ)
    (hb : 0 ≤ b) (hm : 0 ≤ M) {p : ℝ} (hp : 0 ≤ p) (hτ : 0 < τ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ z : V, ∃ C : ℝ, 0 ≤ C ∧ TrialBounds z.val C ∧
      ∀ q : ℝ, q ≤ p → (freeChordRate (d-1) + 3*b*wallPenaltyPrice (d-1)*q + 9*M) * δ *
        massRate (d-1) C R ≤ τ * ‖L z‖^2 := by
  obtain ⟨C,hC,hu⟩ := uniform_trial_bounds hv L
  let k := freeChordRate (d-1) + 3*b*wallPenaltyPrice (d-1)*p + 9*M
  let A := k * massRate (d-1) C R
  have ht := wall_penalty_price_nonneg (d-1)
  have hA : 0 ≤ A := by
    have := massRate_nonneg (d-1) C R
    unfold A k freeChordRate
    positivity
  let δ := min 1 (τ/(A+1))
  have hd : 0 < δ := by unfold δ; positivity
  have hx := (le_div_iff₀ (show 0 < A+1 by positivity)).mp
    (show δ ≤ τ/(A+1) from min_le_right _ _)
  have hk : δ*A ≤ τ := by linarith
  refine ⟨δ,hd,min_le_left _ _,?_⟩
  intro z
  refine ⟨C*‖L z‖,mul_nonneg (zero_le_one.trans hC) (norm_nonneg _),hu z,?_⟩
  intro q hq
  have hq' : freeChordRate (d-1) + 3*b*wallPenaltyPrice (d-1)*q + 9*M ≤ k :=
    add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hq (by positivity))) le_rfl
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq' hd.le)
    (massRate_nonneg _ _ _)).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right hk (sq_nonneg _))
  unfold A massRate
  exact le_of_eq (by ring)

theorem interval_condition {L R : ℝ → V → ℝ} {E A : V → ℝ} {c : ℝ}
    (f : Frame e) (ν : Measure (DrumProof.E (d-1))) [IsFiniteMeasure ν]
    (hl : l < s)
    (ht : LimitPassage L R E c)
    (he : ∀ z, E z ≤ A z + middleBill e b (intervalPush f l s ν) z) :
    TrialPassage e γ b L R A (c + (s-l) * (debitRate d γ b * ν.real univ)) := by
  refine ⟨intervalPush f l s ν,inferInstance,?_⟩
  refine (ht.energy (F := A + middleBill e b (intervalPush f l s ν)) he).mono ?_
  rw [(intervalPush_total f ν hl).2]
  exact le_of_eq (by ring)

end DrumProof.Grid.Frequency
