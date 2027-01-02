-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.ExtensionEnergy
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Barrier
open Module Projection
open scoped InnerProductSpace

variable {H D S K : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    {T : H →ₗ[ℝ] H} {t ζ γ c a : ℝ}

/-- The two restrictions agree on the core, with contraction maps to its space. -/
structure Core (p : Compression D H) (q : Compression S H) (K : Type)
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] where
  left : D →ₗ[ℝ] K
  right : S →ₗ[ℝ] K
  contract (v) : ‖right v‖ ≤ ‖v‖
  common (v) : left (p.Q v) = right (q.Q v)

structure Cap (T : H →ₗ[ℝ] H) : Prop where
  symm : T.IsSymmetric
  positive (x) : 0 ≤ ⟪T x,x⟫_ℝ
  upper (x) : ⟪T x,x⟫_ℝ ≤ 3*‖x‖^2

theorem Cap.norm_le (h : Cap T) (x : H) : ‖T x‖ ≤ 3*‖x‖ := by
  have ht := norm_control h.symm h.positive (by norm_num : (0:ℝ) < 3) h.upper x
  nlinarith only [ht,h.upper x,norm_nonneg x,norm_nonneg (T x)]

theorem Cap.quadratic (h : Cap T) (x y : H) :
    ⟪T y,y⟫_ℝ ≤ 2*⟪T x,x⟫_ℝ + 6*‖y-x‖^2 := by
  have ha := h.positive (x - (y-x))
  have hb := h.upper (y-x)
  simp only [map_sub,inner_sub_left,inner_sub_right] at ha hb
  linarith only [ha,hb]

variable {p : Compression D H} {q : Compression S H}

theorem Core.norm_le (k : Core p q K) (h : Cap T) (u : S) (w : D) :
    ‖k.left (p.cut T w)‖ ≤ ‖q.cut T u‖ + 3*‖p.J w - q.J u‖ := by
  change ‖k.left (p.Q (T (p.J w)))‖ ≤ ‖q.Q (T (q.J u))‖ + _
  rw [k.common]
  have hb := (q.restriction (T (p.J w-q.J u))).trans (h.norm_le _)
  rw [map_sub,map_sub] at hb
  exact (k.contract _).trans (by
    linarith only [hb,norm_sub_norm_le (q.Q (T (p.J w))) (q.Q (T (q.J u)))])

theorem Core.square_le (k : Core p q K) (h : Cap T) (ht : 0 < t) (u : S) (w : D) :
    ‖k.left (p.cut T w)‖^2 ≤ ‖q.cut T u‖^2 + t/16*⟪q.cut T u,u⟫_ℝ +
      (9+432/t)*‖p.J w - q.J u‖^2 := by
  have h₁ : ‖q.cut T u‖^2 ≤ 3*⟪q.cut T u,u⟫_ℝ := by
    rw [q.cut_pair]
    exact (pow_le_pow_left₀ (norm_nonneg _) (q.restriction _) 2).trans
      (norm_control h.symm h.positive (by norm_num : (0:ℝ)<3) h.upper _)
  let y := ‖q.cut T u‖
  let z := ‖p.J w - q.J u‖
  have ht₁ : 6*y*z ≤ t/48*y^2 + 432/t*z^2 := by
    field_simp
    nlinarith only [sq_nonneg (t*y - 144*z)]
  have hn := pow_le_pow_left₀ (norm_nonneg _) (k.norm_le h u w) 2
  unfold y z at ht₁
  linarith only [hn,ht₁,mul_le_mul_of_nonneg_left h₁ ht.le]

def excess (t γ c ζ : ℝ) := γ + (c + 9 + 432/t + 9*t/4)*ζ^2

/-- Combine the cutoff comparison with the loss on the part of D outside the core.
Here a is the uniform lower fraction of the free metric. -/
theorem Core.compare (k : Core p q K) (h : Cap T)
    (ht : 0 < t) (ha : 0 < a) (hc : 0 ≤ c) (hg : 0 ≤ γ)
    (hs : 3*excess t γ c ζ ≤ a*t/8) (u : S) (w : D) {G L : ℝ}
    (hG : a*G^2 ≤ 3*⟪q.cut T u,u⟫_ℝ)
    (hd : ‖p.J w-q.J u‖ ≤ ζ*G)
    (hl : L ≤ ‖p.cut T w‖^2 + t/4*⟪p.cut T w,w⟫_ℝ + (γ+c*ζ^2)*G^2)
    (hk : ‖p.cut T w‖^2 ≤ ‖k.left (p.cut T w)‖^2 + t/8*⟪p.cut T w,w⟫_ℝ) :
    L ≤ ‖q.cut T u‖^2 + t*⟪q.cut T u,u⟫_ℝ := by
  have h₁ : ⟪p.cut T w,w⟫_ℝ ≤ 2*⟪q.cut T u,u⟫_ℝ + 6*‖p.J w-q.J u‖^2 := by
    rw [p.cut_pair,q.cut_pair]
    exact h.quadratic _ _
  have hn : 0 ≤ ⟪q.cut T u,u⟫_ℝ := by rw [q.cut_pair]; exact h.positive _
  have hb : excess t γ c ζ * G^2 ≤ t/8 * ⟪q.cut T u,u⟫_ℝ := by
    apply le_of_mul_le_mul_left _ ha
    have he : 0 ≤ excess t γ c ζ := by unfold excess; positivity
    linarith only [mul_le_mul_of_nonneg_left hG he,mul_le_mul_of_nonneg_right hs hn]
  have hm := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hd 2)
    (show 0 ≤ 9+432/t+9*t/4 by positivity)
  unfold excess at hb
  linarith only [hl,hk,k.square_le h ht u w,mul_le_mul_of_nonneg_left h₁ ht.le,
    hb,hm,mul_nonneg ht.le hn]

end DrumProof.Barrier
