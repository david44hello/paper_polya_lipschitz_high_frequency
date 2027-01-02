-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.PacketMetric
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Packets
open scoped InnerProductSpace

variable {H Y X : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (p : Packets H Y X) {q r h s G C : ℝ}

/-- The primal packet estimate needs only the operator norm of the change. -/
theorem near_of_change (P : X → H) (hq : 0 < q) (hb : ∀ x, ‖p.T x‖ ≤ ‖x‖)
    (hp : ∀ a, ‖p.T (P a) - q • P a‖ ≤ s*‖a‖)
    (hd : ∀ a, ‖p.R a - P a‖ ≤ 2*h*‖a‖)
    (hc : s + 2*(1+q)*h ≤ r) : p.Near q r := by
  intro a
  have he : p.T (p.R a) - q • p.R a = p.T (P a) - q • P a +
      (p.T (p.R a - P a) - q • (p.R a - P a)) := by rw [map_sub,smul_sub]; abel
  rw [he]
  apply (norm_add_le _ _).trans
  have hh := norm_sub_le (p.T (p.R a-P a)) (q • (p.R a-P a))
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hq] at hh
  linarith only [hh,hb (p.R a - P a),hp a,hd a,mul_le_mul_of_nonneg_left (hd a) hq.le,
    mul_le_mul_of_nonneg_right hc (norm_nonneg a)]

/-- The dual estimate uses the restriction only on the deleted pieces. The
operators P and D synthesize the original and the removed packet columns. -/
theorem relative_of_deletion (P D : X → H) (scale : X → X) (hq : 0 < q)
    (hs : 0 ≤ s) (hh : 0 ≤ h) (hc : 0 ≤ C) (v : Y) (z : H)
    (hg : ‖p.T (p.J v)‖ ≤ G) (hz : ‖z‖ ≤ C*G)
    (hp : ∀ a, |⟪P a,p.T (p.J v)-q • p.J v⟫_ℝ| ≤ s*‖a‖*G)
    (hd : ∀ a, ‖D a‖ ≤ h*‖a‖)
    (hpair : ∀ a, ⟪D a,p.J v⟫_ℝ = ⟪D a,z⟫_ℝ)
    (hsc : ∀ a, ‖scale a‖ ≤ 2*‖a‖)
    (hr : ∀ a, p.R a = P (scale a) - D (scale a))
    (hsmall : 2*(s+h*(1+q*C)) ≤ r) :
    ‖p.A (p.T (p.J v)) - q • p.coeff v‖ ≤ r*G := by
  let a := p.A (p.T (p.J v)) - q • p.coeff v
  have hG : 0 ≤ G := (norm_nonneg _).trans hg
  have hb : ‖p.T (p.J v) - q • z‖ ≤ (1+q*C)*G := by
    have ht := norm_sub_le (p.T (p.J v)) (q • z)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hq] at ht
    linarith only [ht,hg,mul_le_mul_of_nonneg_left hz hq.le]
  have he : ‖a‖^2 = ⟪P (scale a),p.T (p.J v)-q • p.J v⟫_ℝ -
      ⟪D (scale a),p.T (p.J v)-q • z⟫_ℝ := by
    calc
      _ = ⟪p.R a,p.T (p.J v)-q • p.J v⟫_ℝ := by
        rw [p.packet_adj,map_sub,map_smul]
        exact (real_inner_self_eq_norm_sq a).symm
      _ = _ := by
        rw [hr,inner_sub_left,inner_sub_right (D _),inner_sub_right (D _),
          real_inner_smul_right,real_inner_smul_right,hpair]
  have hd' := (abs_real_inner_le_norm (D (scale a)) (p.T (p.J v)-q • z)).trans
    (mul_le_mul (hd _) hb (norm_nonneg _) (by positivity))
  have ht : ‖a‖^2 ≤ (s+h*(1+q*C))*‖scale a‖*G := by
    linarith only [he,(abs_le.mp (hp (scale a))).2,(abs_le.mp hd').1]
  change ‖a‖ ≤ _
  by_cases ha : a = 0
  · have hr' : 0 ≤ r := le_trans (by positivity) hsmall
    rw [ha,norm_zero]
    positivity
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr ha)
  linarith only [ht,mul_le_mul_of_nonneg_left (hsc a)
    (show 0 ≤ (s+h*(1+q*C))*G by positivity),
    mul_le_mul_of_nonneg_right hsmall (show 0 ≤ ‖a‖*G by positivity)]

end DrumProof.Grid.Packets
