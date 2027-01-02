-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.WeightedBulk
public import DrumProof.AxisCountError
public import DrumProof.ModesCount
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Barrier
open scoped ENNReal InnerProductSpace

variable {m N : ℕ} {X V : ℝ}

/-- Integrate the strict count with weight 1-t. The error is uniform
over frequencies in (0,1). No corresponding lower count is required. -/
theorem weighted_comparison (hm : 1 ≤ m) (v : Fin N → ℝ) (hv : ∀ i, 0 ≤ v i)
    (hX : 0 ≤ X) (h : ∀ k : ℝ, 0 < k → k ≤ 1 →
      ((Finset.univ.filter fun i => v i < k^2).card : ℝ) ≤ weyl m * k^m * V + X) :
    half v - first v/2 ≤ (π*weyl (m+1) - firstBulk m/2)*V + X := by
  obtain ⟨hw,he⟩ := weighted_modes v hv
  obtain ⟨hb,hb'⟩ := weighted_bulk hm
  have hconst : IntegrableOn (fun _ : ℝ => X) (Ioo 0 1) volume := integrableOn_const (by simp)
  have hi : IntegrableOn (fun t : ℝ => (1-t)*(weyl m * √(1-t^2)^m)*V + X) (Ioo 0 1) :=
    (hb.mul_const V).add hconst
  rw [← he,← hb']
  have hx : X = ∫ _ in Ioo (0:ℝ) 1, X := by
    rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioo]
    norm_num
  calc
    _ ≤ ∫ t in Ioo (0:ℝ) 1, (1-t)*(weyl m * √(1-t^2)^m)*V + X := by
      refine setIntegral_mono_on hw hi measurableSet_Ioo ?_
      intro t ht
      have hp : 0 < 1-t^2 := by nlinarith [ht.1,ht.2]
      have hk : √(1-t^2) ≤ 1 := sqrt_le_one.mpr (sub_le_self _ (sq_nonneg _))
      have hc := h _ (sqrt_pos.mpr hp) hk
      rw [sq_sqrt hp.le] at hc
      have h₁ := mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr ht.2.le)
      have h₂ := mul_le_of_le_one_left hX (sub_le_self (1:ℝ) ht.1.le)
      linarith only [h₁,h₂]
    _ = _ := by
      rw [integral_add (hb.mul_const V) hconst,integral_mul_const]
      exact congrArg (_ + ·) hx.symm

/-- A count estimate in dimension m bounds the half-order Riesz mean
of the penalized form there, minus half its first-order mean. -/
theorem weighted_wall (hm : 1 ≤ m) (h : AxisCountError m) :
    ∃ C : ℝ, 0 < C ∧ ∀ {D : Set (E m)} {hD : MeasurableSet D}
      {σ : Measure (E m)} [IsFiniteMeasure σ], IsOpen D → volume D ≠ ⊤ →
      ∀ e : E m, ‖e‖ = 1 → ∀ w : WallSpectrum hD σ,
      half w.modes.v - first w.modes.v/2 ≤
        (π*weyl (m+1) - firstBulk m/2)*vol D + C * transverse D e 1 := by
  obtain ⟨C,hC,ha⟩ := h
  refine ⟨C,hC,?_⟩
  intro D hD σ hσ ho hf e he w
  apply weighted_comparison hm w.modes.v w.modes.pos
    (mul_nonneg hC.le (transverse_pos hf e zero_le_one))
  intro k hk hk'
  have hb : k^2 ≤ 1 := by nlinarith
  exact le_trans (Nat.cast_le.mpr (modes_count_le hm ho hf w (sq_nonneg _) hb))
    (ha D ho hf e he k hk hk')

end DrumProof.Grid.Frequency
