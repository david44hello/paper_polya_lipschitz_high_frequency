-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.AxialSections
public import DrumProof.PhysicalTransfer
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

variable {d : ℕ} {e : E d} {F Z : Set (E d)} {M γ J A : ℝ}

def maskRate (d : ℕ) := 2*π*|jointPrice d (√2)|
def potentialRate (d : ℕ) (M γ J : ℝ) := 6*π*M*|jointPrice d J|/γ

theorem maskRate_nonneg (d : ℕ) : 0 ≤ maskRate d := by unfold maskRate; positivity

theorem debit_bound {n : ℕ} {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hA : maskRate d ≤ A) (hm : 0 < M) (hg : 0 < γ)
    (h : γ*n ≤ 2*γ*(jointPrice d (√2) * p) + 6*M*(jointPrice d J * q)) :
    π*n ≤ potentialRate d M γ J * q + A*p := by
  have hl : 2*π*jointPrice d (√2) ≤ A := le_trans
    (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)) hA
  have hr : 6*π*M*jointPrice d J ≤ γ*potentialRate d M γ J := by
    rw [potentialRate,mul_div_cancel₀ _ hg.ne']
    exact mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
  apply le_of_mul_le_mul_left _ hg
  linarith only [mul_le_mul_of_nonneg_left h pi_pos.le,mul_le_mul_of_nonneg_right hr hq,
    mul_le_mul_of_nonneg_right hl (mul_nonneg hg.le hp)]

/-- The main dimension coefficient is fixed before the assignment of the
potential. Only the coefficient multiplying its volume depends on M. -/
theorem trial_debit [NeZero (d-1)] (f : Frame e) (he : ‖e‖ = 1)
    (hz : BoxUnion Z) {ν : Measure (E d)} [IsFiniteMeasure ν]
    {V : Submodule ℝ (E d → ℝ)} (hv : Negative F Z M V)
    (hA : maskRate d ≤ A) (hg : 0 < γ) (hm : 0 < M) (hj : √2 ≤ J)
    (hcut : 3*M ≤ γ*(J^2-1)) :
    ∃ n : ℕ, π*n ≤ potentialRate d M γ J * vol Z + A * ν.real univ ∧
      ∃ D : V →ₗ[ℝ] (Fin n → ℝ), ∀ v, D v = 0 →
        energy v.val - mass v.val - γ*(axialKinetic e J v.val + transverseExcess e v.val)
          + γ * (∫ y, (portion (ringCylinder e (√2)) v.val y)^2 ∂ν)
          - 3*M * (∫ y in Z, (portion (belowCylinder e) v.val y)^2) ≤
        energy v.val - mass v.val - M * (∫ y in Z ∩ F, v.val y ^ 2) := by
  have hf : volume Z ≠ ⊤ := hz.isBounded.measure_lt_top.ne
  let σ : Measure (E d) := volume.restrict (Z ∩ F)
  have hσ : σ ≤ volume := Measure.restrict_le_self
  have hh : volume (Z ∩ F) ≠ ⊤ := measure_ne_top_of_subset inter_subset_left hf
  let _ : IsFiniteMeasure σ := ⟨by unfold σ; rw [Measure.restrict_apply_univ]; exact hh.lt_top⟩
  let _ := hv.1
  have hs : 1 ≤ √(2:ℝ) := by norm_num
  obtain ⟨n,hn,D,hD⟩ := trial_conditions (ν := ν) f he hσ hv.2.1 hs hj hg hg hm hcut
  have hd : σ.real univ ≤ vol Z := by
    change (volume.restrict (Z ∩ F)).real univ ≤ _
    rw [Measure.real,Measure.restrict_apply_univ]
    exact measureReal_mono inter_subset_left hf
  have h₀ : 0 ≤ potentialRate d M γ J := by unfold potentialRate; positivity
  refine ⟨n,(debit_bound measureReal_nonneg measureReal_nonneg hA hm hg hn).trans
    (add_le_add (mul_le_mul_of_nonneg_left hd h₀) le_rfl),D,?_⟩
  intro v h
  have hk := hD v h
  unfold retainedBound at hk
  have hm' : σ ≤ volume.restrict Z := Measure.restrict_mono inter_subset_left le_rfl
  have hp := integral_mono_measure hm' (Eventually.of_forall fun _ => sq_nonneg _)
    (portion_energy (hv.2.1 v.property) (below_meas e)).1.integrableOn
  unfold σ at hk hp
  linarith only [hk,mul_le_mul_of_nonneg_left hp hm.le]

end DrumProof.Grid.Frequency
