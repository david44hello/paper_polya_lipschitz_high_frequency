-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Phase
open Filter
open scoped InnerProductSpace

variable {H ι κ : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {N T : H →ₗ[ℝ] H} {r : ι → ℝ} {v : ℝ}

private theorem parseval (b : HilbertBasis κ ℝ H) (x : H) :
    HasSum (fun j => ⟪b j,x⟫_ℝ^2) (‖x‖^2) := by
  simpa only [Real.norm_eq_abs,sq_abs] using b.hasSum_norm_inner_sq x

private theorem double_summable (e : HilbertBasis ι ℝ H) (b : HilbertBasis κ ℝ H)
    (h : ∀ x, ‖N x‖ ≤ ‖x‖) (hr : ∀ i, 0 ≤ r i) (hs : Summable r) :
    Summable (fun p : ι × κ => r p.1 * (⟪b p.2,N (e p.1)⟫_ℝ * ⟪b p.2,e p.1⟫_ℝ)) := by
  let d := fun p : ι × κ => r p.1 * (⟪b p.2,N (e p.1)⟫_ℝ^2 + ⟪b p.2,e p.1⟫_ℝ^2)
  have h₀ : 0 ≤ d := fun p => mul_nonneg (hr p.1) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hh i : HasSum (fun j => d (i,j)) (r i * (‖N (e i)‖^2 + ‖e i‖^2)) :=
    ((parseval b (N (e i))).add (parseval b (e i))).mul_left _
  have hd : Summable d := by
    apply (summable_prod_of_nonneg h₀).mpr
    refine ⟨fun i => (hh i).summable,?_⟩
    apply Summable.of_nonneg_of_le (fun i => tsum_nonneg fun j => h₀ (i,j)) _ (hs.mul_right 2)
    intro i
    rw [(hh i).tsum_eq]
    exact mul_le_mul_of_nonneg_left (by
      have h' := pow_le_pow_left₀ (norm_nonneg _) (h (e i)) 2
      rw [e.orthonormal.norm_eq_one] at h' ⊢
      linarith) (hr i)
  apply Summable.of_norm_bounded hd
  intro p
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hr p.1),abs_mul]
  apply mul_le_mul_of_nonneg_left _ (hr _)
  generalize ⟪b p.2,N (e p.1)⟫_ℝ = x
  generalize ⟪b p.2,e p.1⟫_ℝ = y
  nlinarith only [sq_nonneg (|x|-|y|),sq_abs x,sq_abs y,sq_nonneg x,sq_nonneg y]

/-- Change from an eigenbasis to an arbitrary Hilbert basis in the mixed
trace. No commutation between the symmetric contraction and T is required. -/
theorem mixed_trace (e : HilbertBasis ι ℝ H) (b : HilbertBasis κ ℝ H)
    (hn : N.IsSymmetric) (h : ∀ x, ‖N x‖ ≤ ‖x‖)
    (ht : T.IsSymmetric) (he : ∀ i, T (e i) = r i • e i)
    (hr : ∀ i, 0 ≤ r i) (hs : Summable r)
    (hv : HasSum (fun i => r i * ⟪N (e i),e i⟫_ℝ) v) :
    HasSum (fun j => ⟪N (T (b j)), b j⟫_ℝ) v := by
  let F := fun i j => r i * (⟪b j,N (e i)⟫_ℝ * ⟪b j,e i⟫_ℝ)
  have hf : Summable (Function.uncurry F) := double_summable e b h hr hs
  have h₁ i : (∑' j, F i j) = r i * ⟪N (e i),e i⟫_ℝ := by
    convert ((b.hasSum_inner_mul_inner (N (e i)) (e i)).mul_left (r i)).tsum_eq using 2
    funext j
    unfold F
    rw [real_inner_comm (b j) (N (e i))]
  have h₂ j : (∑' i, F i j) = ⟪N (T (b j)),b j⟫_ℝ := by
    rw [hn]
    convert (e.hasSum_inner_mul_inner (T (b j)) (N (b j))).tsum_eq using 2
    funext i
    unfold F
    rw [ht,he,real_inner_smul_right,← hn,real_inner_comm (e i) (N (b j))]
    ring
  have hm : Summable (fun j => ∑' i, F i j) := hf.prod_symm.prod
  simp_rw [← h₂]
  exact hm.hasSum_iff.mpr (hf.tsum_comm.trans (by simp_rw [h₁]; exact hv.tsum_eq))

end DrumProof.Phase
