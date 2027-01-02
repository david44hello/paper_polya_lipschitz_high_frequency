-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.PacketTrace
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Packets
open Module
open scoped InnerProductSpace

variable {H Y X : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {ι : Type} [Fintype ι] (p : Packets H Y X)
    {x : X} {ε q r : ℝ}

theorem extension_bound (y : Y) : ‖p.J y‖ ≤ ‖y‖ := by
  have h := (real_inner_le_norm (p.Q (p.J y)) y).trans
    (mul_le_mul_of_nonneg_right (p.restrict_bound _) (norm_nonneg y))
  rw [p.section_adj,real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg y]

theorem shrink_bound (hε : 0 < ε) (hε' : ε ≤ 1) (v : H) :
    ‖p.shrink ε v‖ ≤ ‖v‖ := by
  change ‖v-ε • p.R (p.A v)‖ ≤ _
  have he := norm_sub_sq_real v (ε • p.R (p.A v))
  rw [real_inner_smul_right,real_inner_comm (p.R _) v,p.packet_adj,
    real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,abs_of_pos hε] at he
  have hs := pow_le_pow_left₀ (norm_nonneg _) (p.synth (p.A v)) 2
  nlinarith only [he,mul_le_mul_of_nonneg_left hs (sq_nonneg ε),
    mul_le_mul_of_nonneg_right (show ε^2 ≤ 2*ε by nlinarith) (sq_nonneg ‖p.A v‖),
    norm_nonneg v,norm_nonneg (v - ε • p.R (p.A v))]

theorem metric_cap (hε : 0 < ε) (hε' : ε ≤ 1) (hb : ∀ u, ‖p.T u‖ ≤ ‖u‖) (v : Y) :
    ⟪p.metric ε v,v⟫_ℝ ≤ ‖v‖^2 := by
  have hk (u : H) : ⟪p.T u,u⟫_ℝ ≤ ‖u‖^2 := by
    rw [sq]
    exact (real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hb u) (norm_nonneg _))
  rw [p.metric_eval,p.raw_eval]
  have hv := p.extension_bound v
  linarith only [hk (p.J v),hk (p.shrink ε (p.J v)),
    pow_le_pow_left₀ (norm_nonneg _) hv 2,
    pow_le_pow_left₀ (norm_nonneg _) ((p.shrink_bound hε hε' _).trans hv) 2]

def localCost (ε : ℝ) (x : X) :=
  p.delta ε x + 2*(ε/100)*⟪p.metric ε (p.Q (p.R x)),p.Q (p.R x)⟫_ℝ

theorem full_cube (hε : 0 < ε) (hε' : ε ≤ 1/8) (hq : 0 < q)
    (hr : r ≤ q/4) (he : p.Near q r) (hx : ‖x‖ = 1)
    (ha : p.A (p.R x) = x) (hj : p.J (p.Q (p.R x)) = p.R x) :
    p.localCost ε x ≤ -(ε/2-4*(ε/100))*q := by
  let u := p.R x
  have hu : ‖u‖ = 1 := by
    have ht := p.packet_adj x (p.R x)
    rw [ha,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hx] at ht
    unfold u
    nlinarith [norm_nonneg (p.R x)]
  have hl : 3*q/4 ≤ ⟪p.T u,u⟫_ℝ := by
    have h := abs_real_inner_le_norm (p.T u - q • u) u
    rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hu,one_pow,
      mul_one,mul_one] at h
    have h' : ‖p.T u - q • u‖ ≤ r := (he x).trans_eq (by rw [hx,mul_one])
    linarith only [(abs_le.mp (h.trans h')).1,hr]
  have hh : ⟪p.T u,u⟫_ℝ ≤ 2*q := by
    have h := (real_inner_le_norm (p.T u) u).trans (mul_le_mul_of_nonneg_right
      (p.columns hq (by linarith) he x) (norm_nonneg u))
    simpa [hx,hu] using h
  have hsh : p.shrink ε (p.R x) = (1-ε) • p.R x := by simp [shrink,ha,sub_smul]
  have hmet : ⟪p.metric ε (p.Q (p.R x)),p.Q (p.R x)⟫_ℝ ≤ 2*q := by
    rw [p.metric_eval,p.raw_eval,hj,hsh,map_smul,real_inner_smul_left,real_inner_smul_right]
    change (⟪p.T u,u⟫_ℝ + (1-ε)*((1-ε)*⟪p.T u,u⟫_ℝ))/2 ≤ _
    linarith only [hh,mul_le_mul_of_nonneg_right (show (1-ε)^2 ≤ 1 by nlinarith) (p.pos u)]
  have hd : p.delta ε x ≤ -ε*q/2 := by
    rw [delta,hj,ambientProjection,LinearMap.comp_apply,ha]
    change -ε*⟪p.T u,u⟫_ℝ + ε^2/2*⟪p.T u,u⟫_ℝ ≤ _
    linarith only [mul_le_mul_of_nonneg_left hl hε.le,
      mul_le_mul_of_nonneg_left hh (sq_nonneg ε),
      mul_le_mul_of_nonneg_right (show ε^2 ≤ ε/4 by nlinarith) hq.le]
  unfold localCost
  linarith only [hd,mul_le_mul_of_nonneg_left hmet hε.le]

theorem any_cube (hε : 0 < ε) (hε' : ε ≤ 1/8) (hq' : q ≤ 1/2)
    (hb : ∀ u, ‖p.T u‖ ≤ ‖u‖) (hx : ‖x‖ = 1) :
    p.localCost ε x ≤ -(ε/2-4*(ε/100))*q + 1 := by
  have h₁ := (p.synth x).trans_eq hx
  have h₂ := (p.restrict_bound _).trans h₁
  have h₃ := (p.extension_bound _).trans h₂
  have h₄ : ‖p.ambientProjection (p.J (p.Q (p.R x)))‖ ≤ 1 :=
    (p.synth _).trans ((p.analyze _).trans h₃)
  have hcap := (p.metric_cap hε (by linarith) hb _).trans (pow_le_pow_left₀ (norm_nonneg _) h₂ 2)
  have hp (y : H) (hy : ‖y‖ ≤ 1) : |⟪p.T (p.R x),y⟫_ℝ| ≤ 1 :=
    (abs_real_inner_le_norm _ _).trans ((mul_le_mul ((hb _).trans h₁) hy (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  unfold localCost delta
  linarith only [mul_le_mul_of_nonneg_left (abs_le.mp (hp _ h₃)).1 hε.le,
    mul_le_mul_of_nonneg_left (abs_le.mp (hp _ h₄)).2 (sq_nonneg ε),
    mul_le_mul_of_nonneg_left hcap hε.le,hε',show ε^2 ≤ 1/8 by nlinarith,
    mul_le_mul_of_nonneg_left hq' hε.le]

end DrumProof.Grid.Packets
