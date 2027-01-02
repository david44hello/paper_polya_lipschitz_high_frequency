-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.PacketMetric
public import DrumProof.MaskBalance
public import DrumProof.Projection
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid
open Module Projection
open scoped InnerProductSpace

variable {H Y X Z : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z]
    {s t : ℝ} {n : ℕ}

/-- Pay once for each independent condition on the section. -/
theorem restrict_index (domain : Submodule ℝ Y) (L L' : Y → ℝ)
    (T B : Y →ₗ[ℝ] Y) (D : Y →ₗ[ℝ] Z) (h : IndexLE domain L T t n)
    (hpos : ∀ v ∈ domain, D v = 0 →
      ‖B v‖^2 + s * ⟪B v,v⟫_ℝ < L' v → ‖T v‖^2 + t * ⟪T v,v⟫_ℝ < L v) :
    IndexLE domain L' B s (n + finrank ℝ Z) := by
  intro W hw hW hp
  let R := D.comp W.subtype
  let U := (LinearMap.ker R).map W.subtype
  have hsub : U ≤ W := by
    rintro _ ⟨v,_,rfl⟩
    exact v.property
  have hu : finrank ℝ U ≤ n := by
    apply h U (Submodule.finiteDimensional_of_le hsub) (hsub.trans hW)
    rintro _ ⟨v,hv,rfl⟩ hn
    exact hpos _ (hW v.property) (LinearMap.mem_ker.mp hv) (hp _ v.property hn)
  have hd : finrank ℝ (LinearMap.ker R) = finrank ℝ U :=
    ((LinearMap.ker R).equivMapOfInjective W.subtype W.subtype_injective).finrank_eq
  have hr := Submodule.finrank_le (LinearMap.range R)
  have he := R.finrank_range_add_finrank_ker
  omega

namespace Packets
variable (p : Packets H Y X) {ε q r : ℝ} {D : Y →ₗ[ℝ] Z}
    {domain : Submodule ℝ Y} {L G : Y → ℝ}

def adjusted (ε : ℝ) (L : Y → ℝ) (v : Y) := L v - penalty ε * ‖p.coeff v‖^2

theorem adjusted_le (hε : 0 < ε) (L : Y → ℝ) (v : Y) : p.adjusted ε L v ≤ L v := by
  unfold adjusted penalty
  exact sub_le_self _ (by positivity)

theorem small_index [FiniteDimensional ℝ X] (hε : 0 < ε) (h : IndexLE domain L p.raw s n) :
    IndexLE domain (p.adjusted ε L) (p.metric ε) s (n + 2*finrank ℝ X) := by
  rw [two_mul,← Module.finrank_prod]
  apply restrict_index _ _ _ _ _ p.constraints h
  intro v _ hd hp
  rw [p.metric_ker ε hd] at hp
  exact hp.trans_le (p.adjusted_le hε L v)

theorem large_index (hε : 0 < ε) (hL : ∀ v ∈ domain, L v ≤ ⟪p.raw v,v⟫_ℝ)
    (hs : 2 ≤ s) :
    IndexLE domain (p.adjusted ε L) (p.metric ε) s 0 := by
  apply index_vanishes
  intro v hv
  refine (p.adjusted_le hε L v).trans ((hL _ hv).trans ?_)
  linarith only [p.half_raw ε v,sq_nonneg ‖p.metric ε v‖,
    mul_le_mul_of_nonneg_right hs (p.metric_nonneg ε v)]

private theorem square_loss (v : Y) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hq : 0 < q) (hr : r ≤ q) (he : p.Near q r)
    (hg : ‖p.raw v‖ ≤ G v)
    (hadj : ‖p.A (p.T (p.J v)) - q • p.coeff v‖ ≤ r*G v) :
    ‖p.raw v‖^2 - ‖p.metric ε v‖^2 ≤
    penalty ε/2 * ‖p.coeff v‖^2 + leakage ε q r * (G v)^2 := by
  let a := ‖p.coeff v‖
  let z := G v
  have hz : 0 ≤ z := (norm_nonneg _).trans hg
  have hb : 0 < penalty ε := by unfold penalty; positivity
  have h₁ := p.change hε hε' hq hr he v hadj
  rw [norm_sub_rev] at h₁
  have h₂ : ‖p.raw v‖^2 - ‖p.metric ε v‖^2 ≤
      2*z*(ε * (5*q*a + r*z)) := by
    have h₃ := mul_le_mul hg h₁ (norm_nonneg _) hz
    have h₄ := norm_sub_norm_le (p.raw v) (p.metric ε v)
    nlinarith only [h₃,mul_le_mul_of_nonneg_left h₄ (norm_nonneg (p.raw v)),
      sq_nonneg (‖p.raw v‖ - ‖p.metric ε v‖)]
  apply h₂.trans
  change 2*z*(ε*(5*q*a+r*z)) ≤ penalty ε/2*a^2 + leakage ε q r*z^2
  unfold leakage
  field_simp
  nlinarith only [sq_nonneg (penalty ε * a - 10*ε*q*z)]

/-- Estimates on the domain of the transverse form. The second relative packet
estimate is only required on the kernel of the exceptional restrictions D. -/
structure Estimates (domain : Submodule ℝ Y) (L G : Y → ℝ) (D : Y →ₗ[ℝ] Z)
    (ε q r : ℝ) : Prop where
  eps : 0 < ε
  eps_le : ε ≤ 1
  freq : 0 < q
  error : 0 ≤ r
  small : r ≤ q
  absorb : 12*ε^2*q ≤ penalty ε/2
  column : p.Near q r
  form (v) : v ∈ domain → L v ≤ ⟪p.raw v,v⟫_ℝ
  positive (v) : v ∈ domain → 0 < L v → (G v)^2 ≤ 3 * ⟪p.raw v,v⟫_ℝ
  control (v) : v ∈ domain → ‖p.raw v‖ ≤ G v
  relative (v) : v ∈ domain → D v = 0 →
    ‖p.A (p.T (p.J v)) - q • p.coeff v‖ ≤ r*G v

theorem middle_index (h : p.Estimates domain L G D ε q r)
    (hs : 12*leakage ε q r ≤ s) (hs' : s ≤ 2)
    (ht : IndexLE domain L p.raw (s/2) n) :
    IndexLE domain (p.adjusted ε L) (p.metric ε) s (n + finrank ℝ Z) := by
  apply restrict_index _ _ _ _ _ D ht
  intro v hv hd hp
  have hb : 0 < penalty ε := by have := h.eps; unfold penalty; positivity
  have hΛ : 0 ≤ leakage ε q r := by have := h.error; have := h.eps; unfold leakage; positivity
  have h₀ : 0 ≤ s := le_trans (by positivity) hs
  have hvp : 0 < L v := lt_of_le_of_lt
    (add_nonneg (sq_nonneg _) (mul_nonneg h₀ (p.metric_nonneg ε v)))
    (hp.trans_le (p.adjusted_le h.eps L v))
  have h₁ := p.square_loss v h.eps h.eps_le h.freq h.small h.column
    (h.control _ hv) (h.relative _ hv hd)
  have h₂ := mul_le_mul_of_nonneg_left (p.lower ε h.freq h.small h.column v) h₀
  have h₃ : s*ε^2*q ≤ penalty ε/2 := by
    have := h.freq
    linarith only [h.absorb,mul_le_mul_of_nonneg_right (show s ≤ 12 by linarith)
      (show 0 ≤ ε^2*q by positivity)]
  unfold adjusted at hp
  linarith only [hp,h₁,h₂,mul_le_mul_of_nonneg_right h₃ (sq_nonneg ‖p.coeff v‖),
    mul_le_mul_of_nonneg_left (h.positive _ hv hvp) hΛ,
    mul_le_mul_of_nonneg_right hs (p.raw_nonneg v)]

end Packets
end DrumProof.Grid
