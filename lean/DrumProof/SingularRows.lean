-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.WallDensity
public import DrumProof.WeightedRows
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Barrier
open scoped ENNReal InnerProductSpace

variable {n : ℕ}

/-- The remaining estimate concerns the difference between the penalized
square root and the compression of the free Fourier multiplier. All
constants must be independent of the copying margin and the row family. -/
def RowTail (n : ℕ) : Prop :=
  ∃ C t₀ H₀ : ℝ, 0 < C ∧ 0 < t₀ ∧ 10 ≤ H₀ ∧
    ∀ t : ℝ, 0 < t → t < t₀ → t ≤ 1/250 →
    ∀ η : ℝ, 0 < η → η < 1 → ∀ H : ℝ, H₀ ≤ H →
    ∀ (k : ℤ) (s : Finset (Row n)), (∀ p ∈ s, p.1 0 = k) → separatedRows s →
    ∀ w : Penalized H η s, SpectralTail (copied H η s)
      (copied_open H η s).measurableSet (eigRoot w.e w.modes.v) (n+1+3) (C*rowsSize H s) t

theorem estimates_of_tail (h : RowTail n) : WallEstimates n := by
  obtain ⟨C,t₀,H₀,hC,ht,hH,hw⟩ := h
  let A := exp 2 * nashBudget (n+1)
  have ha : 0 < A := mul_pos (exp_pos _) (nashBudget_pos _)
  refine ⟨C+A,t₀,H₀,add_pos hC ha,ht,hH,?_⟩
  intro t ht₁ ht₂ ht₃ η hη hη' H hH' k s hk hs w
  have hh := hH.trans hH'
  let _ := leftWalls_finite H s
  have hd := wall_density (by omega : 1 ≤ n+1) (copy_volumes hh hη hη' hs).1 w
  refine ⟨hd.mono fun _ hx => hx.trans (le_add_of_nonneg_left hC.le),?_⟩
  have hp : 0 ≤ rowsSize H s := by
    have h₀ : 0 < H := by linarith
    exact add_nonneg (by unfold boxCost; positivity) (Finset.sum_nonneg fun _ _ => vol_nonneg _)
  intro r hr hr' U hU hu
  refine (hw t ht₁ ht₂ ht₃ η hη hη' H hH' k s hk hs w r hr hr' U hU hu).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right ha.le) hp) (zero_le_one.trans (logCost_ge_one _ _))

/-- The line counting bound and the singular estimates up to dimension
n+1 suffice for the smooth potential bound and the directional estimate. -/
theorem directional_of_tails (hi : Slice.LineBound) (h : ∀ j, j ≤ n → RowTail j) :
    Potential (n+2) ∧ Directional (n+2) :=
  directional_induction hi fun j hj => estimates_of_tail (h j hj)

end DrumProof.Grid.Frequency
