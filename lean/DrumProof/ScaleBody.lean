-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.SlabShape

@[expose] public noncomputable section
namespace DrumProof.LongSlab
open Set MeasureTheory Metric
open scoped Pointwise

variable {d : ℕ} {U : Set (E d)} {k : ℝ}

private theorem dilateSet_eq_smul (hk : 0 < k) : dilateSet k U = k • U :=
  preimage_smul_inv₀ hk.ne' U

theorem body_scale (hU : Body U) (hk : 0 < k) : Body (dilateSet k U) := by
  rw [dilateSet_eq_smul hk]
  exact ⟨hU.1.smul₀ hk.ne', hU.2.1.smul_set, hU.2.2.1.smul₀ k, hU.2.2.2.smul k⟩

/- The scaling identities below hold for arbitrary sets. We retain the body
and dimension hypotheses for the statements used in the slab estimates. -/
theorem diam_scale : (hU : Body U) → (hk : 0 < k) →
    Metric.diam (dilateSet k U) = k * Metric.diam U := by
  intro _ hk
  rw [dilateSet_eq_smul hk, diam_smul₀, Real.norm_eq_abs, abs_of_pos hk]

/-- The admissible inball radii scale by the same factor as their centers. -/
theorem inradius_scale : (hd : 1 ≤ d) → (hU : Body U) → (hk : 0 < k) →
    inradius (dilateSet k U) = k * inradius U := by
  intro _ _ hk
  rw [dilateSet_eq_smul hk, inradius, inradius, ← smul_eq_mul,
    ← Real.sSup_smul_of_nonneg hk.le]
  apply congrArg sSup
  ext r
  rw [mem_smul_set_iff_inv_smul_mem₀ hk.ne']
  simp only [mem_ofPred_eq, smul_eq_mul, mul_nonneg_iff_of_pos_left (inv_pos.mpr hk),
    subset_smul_set_iff₀ hk.ne', _root_.smul_ball (inv_ne_zero hk.ne'),
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hk)]
  exact and_congr_right fun _ =>
    ((Homeomorph.smulOfNeZero k hk.ne').symm.surjective.exists
      (p := fun x => ball x (k⁻¹ * r) ⊆ U)).symm

/-- The Hausdorff normalization is unchanged under dilation of the frontier. -/
theorem surface_scale : (hd : 1 ≤ d) → (hU : Body U) → (hk : 0 < k) →
    surface (dilateSet k U) = k ^ (d-1) * surface U := by
  intro _ _ hk
  have hf : frontier (k • U) = k • frontier U :=
    ((Homeomorph.smulOfNeZero k hk.ne').image_frontier U).symm
  rw [dilateSet_eq_smul hk, surface, surface, hf,
    Measure.hausdorffMeasure_smul₀ (Nat.cast_nonneg _) hk.ne', NNReal.rpow_natCast,
    ENNReal.toReal_smul, NNReal.smul_def, NNReal.coe_pow, coe_nnNorm, Real.norm_eq_abs,
    abs_of_pos hk, smul_eq_mul, mul_left_comm]

end DrumProof.LongSlab
