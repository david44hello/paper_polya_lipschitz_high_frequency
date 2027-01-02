-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.CoverReduction
public import DrumProof.SlabVolume
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency

set_option autoImplicit false

/-- Sum the row estimates for the prices, tubes and discarded parts of a wall cover. -/
theorem row_totals {N : ℕ} {H a C η X Y W V : ℝ}
    (p c u x y v : ℕ → ℝ)
    (hH : 0 < H) (hC : 0 < C) (hη : 0 < η) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hW : 0 ≤ W)
    (hx : ∑ i ∈ Finset.range N, H * x i = X)
    (hy : ∑ i ∈ Finset.range N, H * y i ≤ Y)
    (hv : ∑ i ∈ Finset.range N, H * v i ≤ V + Y)
    (hp : ∀ i < N, p i ≤ C * (x i + y i))
    (hc : ∀ i < N, c i ≤ C * (η * x i + y i))
    (hu : ∀ i < N, u i ≤ W * v i - a * x i + C * (η * x i + y i)) :
    ((∑ i ∈ Finset.range N, H * u i) ≤ W * V - a * X + (C + W) * (η * X + Y)) ∧
    ((∑ i ∈ Finset.range N, H * p i) ≤ (C + W) * (X + Y)) ∧
    ((∑ i ∈ Finset.range N, H * c i) ≤ (C + W) * (η * X + Y)) := by
  have weighted {f g : ℕ → ℝ} (h : ∀ i < N, f i ≤ g i) :
      (∑ i ∈ Finset.range N, H * f i) ≤ ∑ i ∈ Finset.range N, H * g i :=
    Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (h i (Finset.mem_range.mp hi)) hH.le
  have prices := weighted hu
  have tubes := weighted hp
  have discarded := weighted hc
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    at hx hy hv prices tubes discarded ⊢
  have hηX := mul_nonneg hη.le hX
  refine ⟨?_, ?_, ?_⟩
  · linear_combination prices + W * hv + (C * η - a) * hx + C * hy + mul_nonneg hW hηX
  · linear_combination tubes + C * hx + C * hy + mul_nonneg hW (add_nonneg hX hY)
  · linear_combination discarded + C * η * hx + C * hy + mul_nonneg hW (add_nonneg hηX hY)

end DrumProof.Grid.Frequency
