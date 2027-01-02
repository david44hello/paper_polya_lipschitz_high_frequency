-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.ExtensionRank
public import DrumProof.Projection
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Barrier
open Module
open scoped InnerProductSpace

variable {D H : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem norm_control {B : D →ₗ[ℝ] D} (hs : B.IsSymmetric)
    (hp : ∀ x, 0 ≤ ⟪B x,x⟫_ℝ) {d : ℝ} (hd : 0 < d)
    (hb : ∀ x, ⟪B x,x⟫_ℝ ≤ d * ‖x‖^2) (x : D) :
    ‖B x‖^2 ≤ d * ⟪B x,x⟫_ℝ := by
  have he := hp (d • x - B x)
  simp only [map_sub,map_smul,inner_sub_left,inner_sub_right,real_inner_smul_left,
    real_inner_smul_right,hs (B x) x,real_inner_self_eq_norm_sq] at he
  apply le_of_mul_le_mul_left _ hd
  linarith only [he,hb (B x)]

variable {B E : D →ₗ[ℝ] D} {t a s : ℝ}

/-- The regularization by a positive contraction changes the shift from s to t/4.
There is no commutation hypothesis. -/
theorem corrected_square (hb : B.IsSymmetric) (he : E.IsSymmetric)
    (hB : ∀ x, 0 ≤ ⟪B x,x⟫_ℝ ∧ ⟪B x,x⟫_ℝ ≤ 2*‖x‖^2)
    (hE : ∀ x, 0 ≤ ⟪E x,x⟫_ℝ ∧ ⟪E x,x⟫_ℝ ≤ ‖x‖^2)
    (ht : 0 < t) (hs : s ≤ t/8) (ha : 0 ≤ a) (hat : 64*a ≤ t^2) (x : D) :
    ‖B x‖^2 + s * ⟪B x,x⟫_ℝ ≤
      ‖(B + a • E) x‖^2 + t/4 * ⟪(B + a • E) x,x⟫_ℝ := by
  have h₁ := norm_control hb (fun y => (hB y).1) zero_lt_two (fun y => (hB y).2) x
  have h₂ : ‖E x‖^2 ≤ ⟪E x,x⟫_ℝ := by
    simpa using norm_control he (fun y => (hE y).1) zero_lt_one
      (fun y => by simpa using (hE y).2) x
  have hc : -(t/8 * ⟪B x,x⟫_ℝ) - t/4*a*⟪E x,x⟫_ℝ ≤ 2*a*⟪B x,E x⟫_ℝ := by
    apply le_of_mul_le_mul_left _ ht
    linarith only [sq_nonneg (t*‖B x‖ - 16*a*‖E x‖),
      mul_le_mul_of_nonneg_left (abs_le.mp (abs_real_inner_le_norm (B x) (E x))).1
        (mul_nonneg ht.le ha),mul_le_mul_of_nonneg_left h₁ (sq_nonneg t),
      mul_le_mul_of_nonneg_left h₂ (sq_nonneg a),
      mul_le_mul_of_nonneg_right hat (mul_nonneg ha (hE x).1)]
  simp only [LinearMap.add_apply,LinearMap.smul_apply,norm_add_sq_real,real_inner_smul_right,
    inner_add_left,real_inner_smul_left]
  linarith only [hc,mul_le_mul_of_nonneg_right hs (hB x).1,sq_nonneg ‖a • E x‖]

/-- Construct the positive extension, including its shifted comparison on D and
the rank bound paid on the common opening. -/
theorem extend_comparison [CompleteSpace H] (p : Compression D H)
    [FiniteDimensional ℝ (LinearMap.range (p.cut p.free - B))]
    (hb : B.IsSymmetric) (hB : ∀ x, 0 ≤ ⟪B x,x⟫_ℝ ∧ ⟪B x,x⟫_ℝ ≤ 2*‖x‖^2)
    (ht : 0 < t) (ht' : t ≤ 1/16) :
    ∃ T : H →ₗ[ℝ] H, T.IsSymmetric ∧
      (∀ x, (t^2/1000) * ⟪p.free x,x⟫_ℝ ≤ ⟪T x,x⟫_ℝ ∧ ⟪T x,x⟫_ℝ ≤ 3*‖x‖^2) ∧
      (∀ x, p.Q x = 0 → ⟪T x,x⟫_ℝ ≤ ⟪p.free x,x⟫_ℝ) ∧
      (∀ x, ‖B x‖^2 + 2*t^2*⟪B x,x⟫_ℝ ≤
        ‖p.cut T x‖^2 + t/4 * ⟪p.cut T x,x⟫_ℝ) ∧
      FiniteDimensional ℝ (LinearMap.range (T-p.free)) ∧
      finrank ℝ (LinearMap.range (T-p.free)) ≤
        3*finrank ℝ (LinearMap.range (p.cut p.free - B)) := by
  obtain ⟨T,E,hs,he,hT,hE,hcut,hout,_,_,hf,hr⟩ := p.positive_extension B hb
    (fun x => (hB x).1) (fun x => (hB x).2) (show t^2/1000 ≤ 1 by nlinarith)
  refine ⟨T,hs,hT,hout,?_,hf,hr⟩
  rw [hcut]
  exact corrected_square hb he hB hE ht (by nlinarith) (by positivity) (by nlinarith)

end DrumProof.Barrier
