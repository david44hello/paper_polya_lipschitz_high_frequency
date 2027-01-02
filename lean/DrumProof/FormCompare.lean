-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.FormModes
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Barrier.FormModes
open Module
open scoped InnerProductSpace

variable {F G H : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {J : F →L[ℝ] H} {K : G →L[ℝ] H} (w : FormModes J)

def below (r : ℝ) := Finset.univ.filter (fun i => w.v i < r)

def synth (r : ℝ) : (↥(w.below r) → ℝ) →ₗ[ℝ] F where
  toFun a := ∑ i : w.below r, a i • w.z i.val
  map_add' a b := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' c a := by simp [Finset.smul_sum,smul_smul]

theorem synth_coeff (r : ℝ) (a : ↥(w.below r) → ℝ) (i : w.below r) :
    ⟪J (w.z i.val),J (w.synth r a)⟫_ℝ = a i := by
  have ho := w.ortho.comp (fun i : w.below r => i.val) Subtype.val_injective
  change ⟪J (w.z i.val),J (∑ j : w.below r, a j • w.z j.val)⟫_ℝ = _
  rw [map_sum,inner_sum]
  rw [Finset.sum_eq_single i]
  · rw [map_smul,real_inner_smul_right,real_inner_self_eq_norm_sq,w.ortho.norm_eq_one]
    ring
  · intro j _ hji
    rw [map_smul,real_inner_smul_right,show ⟪J (w.z i.val),J (w.z j.val)⟫_ℝ = 0 from
      ho.2 (Ne.symm hji),mul_zero]
  simp

theorem low (r : ℝ) {a : ↥(w.below r) → ℝ} (ha : a ≠ 0) :
    ‖w.synth r a‖^2 < (1+r) * ‖J (w.synth r a)‖^2 := by
  let x := w.synth r a
  have h₁ : ‖x‖^2 = ∑ i : w.below r, (1+w.v i.val) * (a i)^2 := by
    have he : x = ∑ i : w.below r, a i • w.z i.val := rfl
    rw [← real_inner_self_eq_norm_sq,he, sum_inner]
    apply Finset.sum_congr rfl
    intro i _
    change ⟪a i • w.z i.val,w.synth r a⟫_ℝ = _
    rw [real_inner_smul_left,w.weak,w.synth_coeff]
    ring
  have h₂ : ‖J x‖^2 = ∑ i : w.below r, (a i)^2 := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => lhs; rw [show x = ∑ i : w.below r, a i • w.z i.val from rfl,map_sum]
    rw [sum_inner]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,real_inner_smul_left,w.synth_coeff r a i,sq]
  change ‖x‖^2 < (1+r)*‖J x‖^2
  rw [h₁,h₂,Finset.mul_sum]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
  have hlt (j : w.below r) : 1+w.v j.val < 1+r :=
    add_lt_add_right (Finset.mem_filter.mp j.property).2 _
  exact Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_right (hlt j).le (sq_nonneg _))
    ⟨i,Finset.mem_univ _,mul_lt_mul_of_pos_right (hlt i) (sq_pos_of_ne_zero hi)⟩

theorem high {r : ℝ} (hr : r ≤ 1) (x : F)
    (hx : ∀ i ∈ w.below r, ⟪J (w.z i),J x⟫_ℝ = 0) :
    (1+r)*‖J x‖^2 ≤ ‖x‖^2 := by
  have h : ∑ i, mass (w.v i)*⟪J (w.z i),J x⟫_ℝ^2 ≤ (1-r)*‖J x‖^2 := by
    have he := w.ortho.sum_inner_products_le (s := Finset.univ) (J x)
    simp only [Real.norm_eq_abs,sq_abs] at he
    refine le_trans ?_ (mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hr))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h : w.v i < r
    · rw [hx i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)]
      simp
    exact mul_le_mul_of_nonneg_right
      (max_le (sub_le_sub_left (le_of_not_gt h) _) (sub_nonneg.mpr hr)) (sq_nonneg _)
  linarith only [w.bound x,h]

/-- A form contraction which preserves the volume map can only
increase strict counts through the top threshold, including ties. -/
theorem compare (u : FormModes K) (L : F →ₗ[ℝ] G)
    (hL : ∀ x, ‖L x‖ ≤ ‖x‖) (hk : ∀ x, K (L x) = J x) {r : ℝ} (hr : r ≤ 1) :
    (w.below r).card ≤ (u.below r).card := by
  let M : (↥(w.below r) → ℝ) →ₗ[ℝ] (↥(u.below r) → ℝ) :=
    LinearMap.pi fun i => (innerₗ H (K (u.z i.val))).comp
      (J.toLinearMap.comp (w.synth r))
  have hinj : Function.Injective M := by
    apply (injective_iff_map_eq_zero M).mpr
    intro a ha
    by_contra h
    let x := w.synth r a
    have hx := u.high hr (L x) (by
      intro i hi
      rw [hk]
      exact congrFun ha ⟨i,hi⟩)
    rw [hk] at hx
    exact (w.low r h).not_ge (hx.trans (pow_le_pow_left₀ (norm_nonneg _) (hL x) 2))
  simpa [finrank_pi] using LinearMap.finrank_le_finrank_of_injective hinj

end DrumProof.Barrier.FormModes
