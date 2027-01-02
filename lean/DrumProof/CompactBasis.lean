-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.TraceCompact
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Phase
open Module Module.End Submodule Set Metric Filter TopologicalSpace
open scoped InnerProductSpace Topology

variable {Y ι : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

theorem basis_countable [SeparableSpace Y] (b : HilbertBasis ι ℝ Y) : Countable ι := by
  apply Pairwise.countable_of_isOpen_disjoint (s := fun i => ball (b i) (1/2)) _
    (fun _ => isOpen_ball) (fun _ => nonempty_ball.mpr (by norm_num))
  intro i j hij
  apply ball_disjoint_ball
  rw [dist_eq_norm]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_sub_sq_real,b.orthonormal.norm_eq_one,b.orthonormal.norm_eq_one,
    b.orthonormal.2 hij]
  norm_num

variable [CompleteSpace Y] {T : Y →L[ℝ] Y}

/-- Take Hilbert bases in every eigenspace, including the kernel. Compactness
and symmetry make the union complete even if the kernel is infinite. -/
theorem compact_basis (ht : IsCompactOperator T) (hs : T.IsSymmetric)
    (hp : ∀ x, 0 ≤ ⟪T x,x⟫_ℝ) :
    ∃ (ι : Type) (b : HilbertBasis ι ℝ Y), ∀ i, ∃ r : ℝ, 0 ≤ r ∧ T (b i) = r • b i := by
  let V (r : ℝ) := eigenspace T.toLinearMap r
  have hc (r : ℝ) : IsClosed (V r : Set Y) := by
    have he : (V r : Set Y) = {x : Y | T x = r • x} :=
      Set.ext fun _ => mem_eigenspace_iff
    rw [he]
    exact isClosed_eq (by fun_prop) (by fun_prop)
  have hV (r : ℝ) : CompleteSpace (V r) := (hc r).completeSpace_coe
  choose I b hb using fun r : ℝ => exists_hilbertBasis ℝ (V r)
  let A := Σ r : ℝ, I r
  let u : A → Y := fun i => (b i.1 i.2).val
  have hu : Orthonormal ℝ u := hs.orthogonalFamily_eigenspaces.orthonormal_sigma_orthonormal
    (v_family := fun r i => b r i) (fun r => (b r).orthonormal)
  let W := span ℝ (Set.range u)
  have hd : (⨆ r, V r) ≤ W.topologicalClosure := by
    apply iSup_le
    intro r x hx
    let y : V r := ⟨x,hx⟩
    have he := ((b r).hasSum_repr y).mapL (V r).subtypeL
    apply mem_closure_of_tendsto he
    apply Eventually.of_forall
    intro S
    exact W.sum_mem fun i _ => by
      rw [map_smul]
      exact W.smul_mem _ (subset_span ⟨⟨r,i⟩,rfl⟩)
  have hw : Wᗮ = ⊥ := by
    have he : (⨆ r, V r)ᗮ = ⊥ :=
      ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot ht hs
    rw [← orthogonal_closure]
    exact eq_bot_iff.mpr ((orthogonal_le hd).trans_eq he)
  refine ⟨A,HilbertBasis.mkOfOrthogonalEqBot hu hw,?_⟩
  intro i
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  have hm : T (u i) = i.1 • u i := mem_eigenspace_iff.mp (b i.1 i.2).property
  have hp' := hp (u i)
  rw [hm,real_inner_smul_left,real_inner_self_eq_norm_sq,hu.norm_eq_one] at hp'
  exact ⟨i.1,by simpa using hp',hm⟩

end DrumProof.Phase
