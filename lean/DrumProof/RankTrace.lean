-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.PacketTrace
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Barrier
open Module
open scoped InnerProductSpace

set_option autoImplicit false

/-- A symmetric finite-rank perturbation changes the diagonal sum after a
contraction by at most its norm bound times its rank. -/
theorem rank_trace {S ι : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    (b : HilbertBasis ι ℝ S) (A B N : S →ₗ[ℝ] S)
    [FiniteDimensional ℝ (LinearMap.range (B - A))] {C t : ℝ}
    (hs : (B - A).IsSymmetric) (hc : ∀ x, ‖(B - A) x‖ ≤ C * ‖x‖)
    (hn : ∀ x, ‖N x‖ ≤ ‖x‖) (ht : HasSum (fun i => ⟪N (A (b i)),b i⟫_ℝ) t) :
    ∃ t' : ℝ, HasSum (fun i => ⟪N (B (b i)),b i⟫_ℝ) t' ∧
      |t' - t| ≤ C * finrank ℝ (LinearMap.range (B - A)) := by
  let D := B - A
  let U := LinearMap.range D
  let e := stdOrthonormalBasis ℝ U
  let d := fun j => ⟪N (e j).val,D (e j).val⟫_ℝ
  have hd : HasSum (fun i => ⟪N (D (b i)),b i⟫_ℝ) (∑ j, d j) :=
    Grid.packet_cycle b e (D.comp U.subtype) (N.comp U.subtype) D.rangeRestrict
      (fun x y => hs x.val y)
  refine ⟨t + ∑ j, d j, ?_, ?_⟩
  · convert ht.add hd using 1
    funext i
    change _ = ⟪N (A (b i)),b i⟫_ℝ + ⟪N ((B - A) (b i)),b i⟫_ℝ
    rw [LinearMap.sub_apply,map_sub,inner_sub_left,add_comm,sub_add_cancel]
  · rw [add_sub_cancel_left]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    have bound (j) : |d j| ≤ C := by
      let v := (e j).val
      have hv : ‖v‖ = 1 := e.orthonormal.1 j
      have hN : ‖N v‖ ≤ 1 := (hn v).trans_eq hv
      have hD : ‖D v‖ ≤ C := by simpa only [hv,mul_one] using hc v
      exact (abs_real_inner_le_norm (N v) (D v)).trans
        ((mul_le_mul hN hD (norm_nonneg _) zero_le_one).trans_eq (one_mul C))
    exact (Finset.sum_le_sum fun j _ => bound j).trans_eq (by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm])

end DrumProof.Barrier
