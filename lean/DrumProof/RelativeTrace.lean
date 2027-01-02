-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.RankTrace
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Barrier
open Module
open scoped InnerProductSpace

set_option autoImplicit false

/-- A finite orthonormal family detects at most the norm bound times the
rank of a symmetric operator, even when the family does not span. -/
theorem rank_trace_finite {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (B : H →ₗ[ℝ] H) [FiniteDimensional ℝ (LinearMap.range B)]
    {δ : ℝ} (hs : B.IsSymmetric) (hc : ∀ v, ‖B v‖ ≤ δ * ‖v‖)
    {ι : Type} [Fintype ι] {e : ι → H} (he : Orthonormal ℝ e) :
    |∑ i, ⟪B (e i),e i⟫_ℝ| ≤ δ * finrank ℝ (LinearMap.range B) := by
  let U := LinearMap.range B
  let u := stdOrthonormalBasis ℝ U
  let c : H → EuclideanSpace ℝ ι := fun v => WithLp.toLp 2 fun i => ⟪e i,v⟫_ℝ
  have hC (v : H) : ‖c v‖ ≤ ‖v‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg v)
    rw [EuclideanSpace.norm_sq_eq]
    exact he.sum_inner_products_le v
  have cycle : ∑ i, ⟪B (e i),e i⟫_ℝ = ∑ j, ⟪c (B (u j).val),c (u j).val⟫_ℝ := by
    simp_rw [PiLp.inner_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ⟪U.subtype (B.rangeRestrict (e i)),e i⟫_ℝ = _
    rw [← u.sum_repr' (B.rangeRestrict (e i)),map_sum,sum_inner]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul,real_inner_smul_left,Real.inner_apply]
    change ⟪(u j).val,B (e i)⟫_ℝ * ⟪(u j).val,e i⟫_ℝ =
      ⟪e i,B (u j).val⟫_ℝ * ⟪e i,(u j).val⟫_ℝ
    rw [← hs,real_inner_comm (e i) (B _),real_inner_comm (e i) (u j).val]
  rw [cycle]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have bound (j) : |⟪c (B (u j).val),c (u j).val⟫_ℝ| ≤ δ := by
    let v := (u j).val
    have hv : ‖v‖ = 1 := u.orthonormal.1 j
    have hB : ‖B v‖ ≤ δ := by simpa only [hv,mul_one] using hc v
    exact (abs_real_inner_le_norm (c (B v)) (c v)).trans
      ((mul_le_mul (hC (B v)) ((hC v).trans_eq hv) (norm_nonneg _) (norm_nonneg _)).trans
        ((mul_one _).trans_le hB))
  exact (Finset.sum_le_sum fun j _ => bound j).trans_eq (by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm])

end DrumProof.Barrier
