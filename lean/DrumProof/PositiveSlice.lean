-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.CompactBasis
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Barrier
open Metric Set
open scoped InnerProductSpace

set_option autoImplicit false

/-- The modes above one half form a finite family. Keeping just these modes
gives an upper bound for the quadratic form of twice the operator minus the identity. -/
theorem positive_slice {X ι : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] (T : X →L[ℝ] X) (hT : IsCompactOperator T)
    (b : HilbertBasis ι ℝ X) (r : ι → ℝ) (hr : ∀ i, T (b i) = r i • b i) :
    ∃ (N : ℕ) (a : Fin N ↪ ι), (∀ i, 1/2 < r (a i)) ∧
      (∀ i, 1/2 < r i → i ∈ Set.range a) ∧
      ∀ x : X, 2 * ⟪T x,x⟫_ℝ - ‖x‖^2 ≤ ∑ i, (2*r (a i) - 1) * ⟪b (a i),x⟫_ℝ^2 := by
  let S := {i : ι | 1/2 < r i}
  have hS : Finite S := by
    obtain ⟨K,hK,hTK⟩ := hT.image_closedBall_subset_compact 1
    obtain ⟨s,_,hs,hcover⟩ := hK.finite_cover_balls (show (0:ℝ) < 1/4 by norm_num)
    have hnear (i : S) : ∃ y : s, dist (T (b i)) y < 1/4 := by
      have hi : b i ∈ closedBall (0 : X) 1 := by
        rw [mem_closedBall,dist_zero_right,b.orthonormal.norm_eq_one]
      obtain ⟨y,hy,hd⟩ := mem_iUnion₂.mp (hcover (hTK ⟨b i,hi,rfl⟩))
      exact ⟨⟨y,hy⟩,hd⟩
    choose c hc using hnear
    have : Finite s := hs.to_subtype
    refine Finite.of_injective c ?_
    intro i j hij
    by_contra hne
    have hne' : i.val ≠ j.val := fun h => hne (Subtype.ext h)
    -- The coordinate along b i separates these two images by more than one half.
    have hsep : r i ≤ dist (T (b i)) (T (b j)) := by
      have h := real_inner_le_norm (b i) (T (b i) - T (b j))
      rw [inner_sub_right,hr,hr,real_inner_smul_self_right,real_inner_smul_right,
        b.orthonormal.2 hne',b.orthonormal.norm_eq_one] at h
      simpa [dist_eq_norm,hr] using h
    have hd := dist_triangle_right (T (b i)) (T (b j)) (c j).val
    have hi := hc i
    rw [hij] at hi
    linarith only [show 1/2 < r i from i.property,hsep,hd,hi,hc j]
  obtain ⟨N,⟨e⟩⟩ := Finite.exists_equiv_fin S
  let a : Fin N ↪ ι := ⟨fun i => (e.symm i).val,Subtype.val_injective.comp e.symm.injective⟩
  have ha (i : ι) (hi : 1/2 < r i) : i ∈ Set.range a := by
    exact ⟨e ⟨i,hi⟩,congrArg Subtype.val (e.symm_apply_apply ⟨i,hi⟩)⟩
  refine ⟨N,a,fun i => (e.symm i).property,ha,?_⟩
  intro x
  let q := fun i => (2*r i - 1) * ⟪b i,x⟫_ℝ^2
  have hq : HasSum q (2 * ⟪T x,x⟫_ℝ - ‖x‖^2) := by
    have ht := ((b.hasSum_repr x).mapL T).mapL (innerSL ℝ x)
    rw [real_inner_comm x (T x)]
    refine ((ht.mul_left 2).sub (b.hasSum_norm_inner_sq x)).congr_fun ?_
    intro i
    dsimp only [q]
    rw [innerSL_apply_apply,map_smul,hr,b.repr_apply_apply,real_inner_smul_right,
      real_inner_smul_right,real_inner_comm (b i) x,Real.norm_eq_abs,sq_abs]
    ring
  -- After negation all the omitted terms are nonnegative.
  refine neg_le_neg_iff.mp (hasSum_le_inj a a.injective ?_ (fun _ => le_rfl)
    (hasSum_fintype (fun i => q (a i))).neg hq.neg)
  intro i hi
  have hle : r i ≤ 1/2 := le_of_not_gt (fun h => hi (ha i h))
  exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hle]) (sq_nonneg _))

end DrumProof.Barrier
