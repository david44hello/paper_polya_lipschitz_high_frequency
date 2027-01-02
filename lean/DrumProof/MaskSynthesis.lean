-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.EndpointMask
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Mask
open MeasureTheory Set Function
open scoped InnerProductSpace

variable {m d : ℕ} {ι : Type} [Fintype ι] {S : ι → Set (E m)} {v : ι → Wave m}
    {F : Set (E d)} {e : E d} {f : Frame e} {H α C h : ℝ}

theorem disjoint_synthesis (hs : Pairwise (Disjoint on S)) (hv : ∀ i, Supported (v i) (S i))
    (hb : ∀ i, ‖v i‖ ≤ h) (a : ι → ℝ) :
    ‖∑ i, a i • v i‖^2 ≤ h^2 * ∑ i, (a i)^2 := by
  classical
  rw [← real_inner_self_eq_norm_sq,sum_inner,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [inner_sum,Finset.sum_eq_single i]
  · rw [real_inner_self_eq_norm_sq,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hb i) 2) (sq_nonneg _)
  · intro j _ hj
    rw [real_inner_smul_left,real_inner_smul_right,
      disjoint_inner (hv i) (hv j) (hs (Ne.symm hj)),mul_zero,mul_zero]
  simp

theorem column_change (ho : IsOpen F) (hh : 0 < H)
    (c : ι → Index d) (hi : Function.Injective c) (l r : ι → ℝ)
    (u : ι → Wave (d-1)) (hu : ∀ i, Supported (u i) (cube H (c i)))
    (hn : ∀ i, ‖u i‖ = 1) (hc : ∀ i, ∀ᵐ x, |u i x| ≤ C)
    (hl : ∀ i, occupied F f H (c i) (l i) ≤ α*H^(d-1))
    (hr : ∀ i, occupied F f H (c i) (r i) ≤ α*H^(d-1))
    (hs : 0 ≤ h) (hs' : h ≤ 1/2) (hsmall : 2*α*H^(d-1)*C^2 ≤ h^2)
    (a : ι → ℝ) :
    ‖(∑ i, a i • masked (ends_measurable ho f H (c i) (l i) (r i)) (u i)) -
      ∑ i, a i • u i‖^2 ≤ (2*h)^2 * ∑ i, (a i)^2 := by
  let w := fun i => masked (ends_measurable ho f H (c i) (l i) (r i)) (u i)
  have hw (i) : Supported (w i - u i) (cube H (c i)) := by
    have ht : Supported (w i) (cube H (c i) \ ends F f H (c i) (l i) (r i)) :=
      masked_support _ (hu i)
    unfold Supported
    filter_upwards [ht,hu i,Lp.coeFn_sub (w i) (u i)] with x hx hy he
    intro h
    rw [he,Pi.sub_apply,hx (fun k => h k.1),hy h,sub_zero]
  have hb (i) : ‖w i - u i‖ ≤ 2*h := by
    have hd := le_of_sq_le_sq ((ends_loss ho (hl i) (hr i) (u i) (hc i)).trans hsmall) hs
    exact (masked_control _ _ (hn i) (hd.trans hs')).2.2.trans
      (mul_le_mul_of_nonneg_left hd zero_le_two)
  rw [← Finset.sum_sub_distrib]
  simp_rw [← smul_sub]
  exact disjoint_synthesis (fun _ _ hij => cube_disjoint hh (hi.ne hij)) hw hb a

end DrumProof.Grid.Mask
