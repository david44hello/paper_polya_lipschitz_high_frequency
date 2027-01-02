-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Tactic

@[expose] public noncomputable section
open scoped InnerProductSpace
namespace DrumProof.Projection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {D Q : H →ₗ[ℝ] H} {a : ℝ}

/-- Cauchy's inequality for the positive form induced by D with the weight
used in the projection correction. No commutation of D with the projection is needed. -/
theorem cross_term (hs : D.IsSymmetric) (hp : ∀ x, 0 ≤ ⟪D x,x⟫_ℝ)
    (hb : ∀ x, ⟪D x,x⟫_ℝ ≤ 2 * ‖x‖^2) (ha : 0 < a) (x y : H) :
    -(a * ⟪D x,x⟫_ℝ) - 72 * a^5 * ‖y‖^2 ≤ 2 * (6 * a^3) * ⟪D x,y⟫_ℝ := by
  have h := hp (x + (6*a^2) • y)
  rw [map_add,map_smul,inner_add_left,inner_add_right,inner_add_right,
    real_inner_smul_right,real_inner_smul_left,real_inner_smul_left,
    real_inner_smul_right,hs y x,real_inner_comm (D x) y] at h
  linarith only [mul_nonneg ha.le h,
    mul_le_mul_of_nonneg_left (hb y) (show 0 ≤ 36*a^5 by positivity)]

/-- Projection correction common to Proposition 5.2, Proposition A3.4 and Proposition B4.1.
Here a is the fourth root of the approximation tolerance. -/
theorem corrected (hs : D.IsSymmetric) (hp : ∀ x, 0 ≤ ⟪D x,x⟫_ℝ)
    (hb : ∀ x, ⟪D x,x⟫_ℝ ≤ 2 * ‖x‖^2) (hq : ∀ x, ⟪Q x,x⟫_ℝ = ‖Q x‖^2)
    (ha : 0 < a) (ht : a ≤ 1/9) {x : H} {L s : ℝ}
    (hL : L ≤ ‖D x‖^2 + a * ⟪D x,x⟫_ℝ + 4 * a^4 * ‖Q x‖^2)
    (h : 2*a ≤ s) :
    L ≤ ‖(D + (6*a^3) • Q) x‖^2 + s * ⟪(D + (6*a^3) • Q) x,x⟫_ℝ := by
  have h₁ := cross_term hs hp hb ha x (Q x)
  have h₂ := mul_nonneg (show 0 ≤ 8 - 72*a by linarith) (show 0 ≤ a^4*‖Q x‖^2 by positivity)
  have h₃ := mul_le_mul_of_nonneg_right h
    (add_nonneg (hp x) (show 0 ≤ 6*a^3*‖Q x‖^2 by positivity))
  simp only [LinearMap.add_apply,LinearMap.smul_apply,norm_add_sq_real,inner_add_left,
    real_inner_smul_left,real_inner_smul_right,hq]
  linarith only [hL,h₁,h₂,h₃,sq_nonneg ‖(6*a^3) • Q x‖]

/-- Upper bound for the positive index of L minus the squared metric and s times the metric,
on the specified form domain. Only finite trial dimensions are tested. -/
def IndexLE (domain : Submodule ℝ H) (L : H → ℝ) (T : H →ₗ[ℝ] H) (s : ℝ) (n : ℕ) : Prop :=
  ∀ V : Submodule ℝ H, FiniteDimensional ℝ V → V ≤ domain →
    (∀ x ∈ V, x ≠ 0 → ‖T x‖^2 + s * ⟪T x,x⟫_ℝ < L x) → Module.finrank ℝ V ≤ n

/-- On the kernel of the change both energy terms agree. This improves the factor
three in Section 5 to one and works also for unbounded form domains. -/
theorem perturb_index {domain : Submodule ℝ H} {L : H → ℝ} {T B : H →ₗ[ℝ] H}
    {s : ℝ} {n : ℕ} (h : IndexLE domain L T s n)
    [FiniteDimensional ℝ (LinearMap.range (B-T))] :
    IndexLE domain L B s (n + Module.finrank ℝ (LinearMap.range (B-T))) := by
  intro V hfin hV hpos
  let R := (B-T).comp V.subtype
  let W := (LinearMap.ker R).map V.subtype
  have hsub : W ≤ V := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  have hdim : Module.finrank ℝ W ≤ n := by
    apply h W (Submodule.finiteDimensional_of_le hsub) (hsub.trans hV)
    rintro _ ⟨x,hx,rfl⟩ hn
    have he := LinearMap.mem_ker.mp hx
    change B x.val - T x.val = 0 at he
    change ‖T x.val‖^2 + s * ⟪T x.val,x.val⟫_ℝ < L x.val
    rw [← sub_eq_zero.mp he]
    exact hpos _ x.property hn
  have hw : Module.finrank ℝ (LinearMap.ker R) = Module.finrank ℝ W :=
    ((LinearMap.ker R).equivMapOfInjective V.subtype V.subtype_injective).finrank_eq
  have hle : LinearMap.range R ≤ LinearMap.range (B-T) := by
    rintro _ ⟨v,rfl⟩
    exact ⟨v.val,rfl⟩
  have hr := Submodule.finrank_mono hle
  have he := R.finrank_range_add_finrank_ker
  omega

theorem index_vanishes {domain : Submodule ℝ H} {L : H → ℝ} {B : H →ₗ[ℝ] H} {s : ℝ}
    (h : ∀ x ∈ domain, L x ≤ ‖B x‖^2 + s * ⟪B x,x⟫_ℝ) :
    IndexLE domain L B s 0 := by
  intro V _ hV hpos
  have hv : V = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    have hz : x = 0 := by_contra fun hn => (hpos x hx hn).not_ge (h x (hV hx))
    simp [hz]
  simp [hv]

end DrumProof.Projection
