-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.ConeAlgebra
public import DrumProof.ConeRoot
public import DrumProof.ConeTangent
public import DrumProof.ConeBounds
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Real Metric
open scoped InnerProductSpace

set_option autoImplicit false

namespace Cone

variable {m : ℕ} {v : E m} {σ h : ℝ}

private theorem past_eval {q : E m → ℂ} (hq : Past v q) (P : Polynomial ℂ) :
    Past v (fun ξ => P.eval (q ξ)) := by
  induction P using Polynomial.induction_on with
  | C a =>
    simp only [Polynomial.eval_C]
    exact .const a
  | add _ _ ih ig =>
    simp only [Polynomial.eval_add]
    exact ih.add ig
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc]
    simp only [Polynomial.eval_mul,Polynomial.eval_X] at ih ⊢
    exact ih.mul hq

/-- Scaling before tangential approximation absorbs its additive slack while
keeping the approximants in the closed unit disk everywhere. -/
private theorem tangent_unit (hv : ‖v‖ = 1) (p : E m → ℂ) (hc : Continuous p)
    (hb : ∀ ξ, ‖p ξ‖ ≤ 1) : BoundedBy v (fun ξ => p (side v ξ)) 1 := by
  intro K hK δ hδ
  let M := 2/δ
  have hM : 0 < M := by positivity
  have hd : 0 < M+1 := by positivity
  have hscale (ξ : E m) : ‖p ξ * (M : ℂ)‖ ≤ M := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hM.le]
    exact mul_le_of_le_one_left hM.le (hb ξ)
  have ht : BoundedBy v (fun ξ => p (side v ξ) * (M : ℂ)) (M+1) :=
    tangent_approx hv (fun η => p η * (M : ℂ)) (hc.mul continuous_const) hscale
  obtain ⟨q,hq,hbound,he⟩ := ht K hK 1 zero_lt_one
  refine ⟨fun ξ => q ξ / (↑(M+1) : ℂ),?_,fun ξ => ?_,fun ξ hξ => ?_⟩
  · simp only [div_eq_mul_inv]
    exact hq.mul (.const _)
  · rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hd.le,div_le_one₀ hd]
    exact hbound ξ
  dsimp only
  rw [sub_div' (Complex.ofReal_ne_zero.mpr hd.ne'),norm_div,Complex.norm_real,
    Real.norm_of_nonneg hd.le,div_le_iff₀ hd,Complex.ofReal_add,Complex.ofReal_one,
    mul_add,mul_one,add_sub_right_comm]
  refine (norm_add_le _ _).trans ((add_le_add (he ξ hξ) (hb _)).trans ?_)
  rw [mul_add,mul_one,show δ * M = 2 from mul_div_cancel₀ _ hδ.ne']
  linarith

/-- Split off the past shift in the axial direction. -/
private theorem phase_approx (hv : ‖v‖ = 1) (hh : 0 < h) {b : E m → ℝ}
    (hb : Continuous b) :
    BoundedBy v (fun ξ => Complex.exp (Complex.I * (h * (axis v ξ + b (side v ξ)) : ℝ))) 1 := by
  let p (η : E m) := Complex.exp (Complex.I * (h * b η : ℝ))
  have hc : Continuous p := by unfold p; fun_prop
  have ht : Past v (tone (-h • v)) := by
    apply Past.single
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq,hv,one_pow,mul_one]
    exact neg_nonpos.mpr hh.le
  have ha (ξ : E m) : tone (-h • v) ξ = Complex.exp (Complex.I * (h * axis v ξ : ℝ)) := by
    rw [tone,real_inner_smul_left,neg_mul,neg_neg,Real.fourierChar_apply,axis,
      mul_left_comm (2*π) h,mul_comm _ Complex.I]
  intro K hK δ hδ
  obtain ⟨q,hq,hbound,he⟩ := tangent_unit hv p hc
    (fun _ => (Complex.norm_exp_I_mul_ofReal _).le) K hK δ hδ
  refine ⟨_,ht.mul hq,fun ξ => ?_,fun ξ hξ => ?_⟩
  · rw [norm_mul,tone,Circle.norm_coe,one_mul]
    exact hbound ξ
  dsimp only
  rw [mul_add h,Complex.ofReal_add,mul_add,Complex.exp_add,← ha,← mul_sub,
    norm_mul,tone,Circle.norm_coe,one_mul]
  exact he ξ hξ

private theorem branch_side_approx (hv : ‖v‖ = 1) (hs : 0 < σ) {b : E m → ℝ}
    (hb : Continuous b) : Approx v (fun ξ => branch σ (axis v ξ + b (side v ξ))) := by
  refine ⟨4/√σ + 1,by positivity,?_⟩
  intro K hK δ hδ
  let x (ξ : E m) := axis v ξ + b (side v ξ)
  have hx : Continuous x := by unfold x axis side; fun_prop
  obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn hx.continuousOn
  have hr : 0 < max 1 R := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨h,P,hh,hP,he⟩ := branch_approx hs (half_pos hδ) hr
  have hu := (isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous P.continuousOn
  obtain ⟨ε,hε,hnear⟩ := Metric.uniformContinuousOn_iff_le.mp hu _ (half_pos hδ)
  obtain ⟨q,hq,hbound,herr⟩ := phase_approx hv hh hb K hK ε hε
  refine ⟨_,past_eval hq P,fun ξ => hP _ (hbound ξ),?_⟩
  intro ξ hξ
  have hxr : |x ξ| ≤ max 1 R := by
    rw [← Real.norm_eq_abs]
    exact (hR ξ hξ).trans (le_max_right _ _)
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (he _ hxr) ?_).trans_eq (add_halves δ))
  rw [← dist_eq_norm]
  apply hnear _ (mem_closedBall_zero_iff.mpr (Complex.norm_exp_I_mul_ofReal _).le)
    _ (mem_closedBall_zero_iff.mpr (hbound ξ))
  rw [dist_eq_norm]
  exact herr ξ hξ

/-- Both shifted branches have bounded approximation by past shifts. -/
theorem pair_approx (hv : ‖v‖ = 1) (hs : 0 < σ) : Approx v (pair v σ) := by
  have hb : Continuous (fun η : E m => √(1 - kin η)) := by unfold kin; fun_prop
  have hp := branch_side_approx hv hs hb
  have hn := branch_side_approx hv hs hb.neg
  unfold pair
  simpa only [height,sub_eq_add_neg,Pi.neg_apply] using hp.mul hn

end Cone

end DrumProof.Grid.Frequency
