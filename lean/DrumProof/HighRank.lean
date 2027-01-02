-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.Basic
public import DrumProof.Variational
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology

variable {d : ℕ} {U : Set (E d)} {k c : ℝ}

theorem convexGain_pos (hd : 1 ≤ d) (hU : Body U) (hc : 0 < c) (hk : 0 < k) :
    0 < convexGain c U k := by
  have hv := hU.drum.vol_pos
  have hr := hU.inradius_pos hd
  unfold convexGain
  positivity

theorem convexGain_mono (hd : 1 ≤ d) (hU : Body U) (hk : 0 < k)
    {a b : ℝ} (hab : a ≤ b) : convexGain a U k ≤ convexGain b U k := by
  have hv := hU.drum.vol_pos
  have hr := hU.inradius_pos hd
  unfold convexGain
  gcongr

/-- Convert the surface deduction to a volume deduction using the inner layer bound. -/
theorem gain_le_surface (hd : 1 ≤ d) (hU : Body U)
    (hlayer : vol U ≤ inradius U * surface U) (hc : 0 < c) (hk : 0 < k) :
    convexGain c U k ≤ c * surface U * k ^ (d-1) := by
  have hr := hU.inradius_pos hd
  have hs := pos_of_mul_pos_right (hU.drum.vol_pos.trans_le hlayer) hr.le
  rw [convexGain, div_le_iff₀ (by positivity)]
  calc
    _ ≤ c * (inradius U * surface U) * k ^ d := by gcongr
    _ = c * surface U * k ^ (d-1) * (k * inradius U) := by
      conv => lhs; rhs; rw [← Nat.sub_add_cancel hd, pow_succ]
      ring
    _ ≤ _ := by gcongr; linarith

/-- If both scale-free tests fail, their product bounds k times the diameter. -/
theorem small_volume_of_small_tests {U : Set (E 3)} (hU : Body U) {K C : ℝ}
    (hC : 0 < C) (hk : 0 < k) (h₁ : k * inradius U < K)
    (h₂ : Metric.diam U / inradius U < C) :
    vol U * k ^ 3 ≤ (C*K)^3 * (Real.pi * 4 / 3) := by
  have hr := hU.inradius_pos (by decide)
  have hs := (div_lt_iff₀ hr).mp h₂
  have hdiam : Metric.diam U * k ≤ C*K := by
    calc
      _ ≤ C * inradius U * k := by gcongr
      _ = C * (k * inradius U) := by ring
      _ ≤ _ := by gcongr
  calc
    _ ≤ Metric.diam U ^ 3 * (Real.pi * 4 / 3) * k ^ 3 := by
      exact mul_le_mul_of_nonneg_right (vol_le_diam_cube hU) (by positivity)
    _ = (Metric.diam U * k)^3 * (Real.pi * 4 / 3) := by ring
    _ ≤ _ := by have := Metric.diam_nonneg (s := U); gcongr

/-- Inner parallel layer inequality for bounded open convex bodies. -/
def LayerBound (d : ℕ) : Prop := ∀ U : Set (E d), Body U → vol U ≤ inradius U * surface U

theorem long_three (h₁ : Eccentric 3) (hJohn : JohnExistence 3) : LongThree := by
  obtain ⟨C,c,hC,hc,h⟩ := h₁
  refine ⟨C,hC,?_⟩
  intro U hU he k hk
  obtain ⟨x,T,hT⟩ := hJohn U hU
  exact (convexGain_pos (by decide) hU hc hk).trans_le
    (h U hU x T hT k hk (.inl ⟨rfl,he⟩))

/-- Theorem 11.1, count estimate from Theorems 1.1 and 9.1 and two geometric facts. -/
theorem high_volume_three (h₁ : Eccentric 3) (h₉ : UniformSurface 3)
    (hJohn : JohnExistence 3) (hlayer : LayerBound 3) : HighVolume 3 := by
  obtain ⟨C,c,hC,hc,he⟩ := h₁
  obtain ⟨K,b,hK,hb,hs⟩ := h₉
  refine ⟨(C*K)^3 * (Real.pi * 4 / 3) + 1, min b c, by positivity, lt_min hb hc, ?_⟩
  intro U hU k hk hv
  by_cases h : K ≤ k * inradius U
  · exact (convexGain_mono (by decide) hU hk (min_le_left b c)).trans
      ((gain_le_surface (by decide) hU (hlayer U hU) hb hk).trans (hs U hU k h))
  have hlong : C ≤ Metric.diam U / inradius U := by
    by_contra! hshort
    have hu := small_volume_of_small_tests hU hC hk (lt_of_not_ge h) hshort
    linarith
  obtain ⟨x,T,hT⟩ := hJohn U hU
  exact (convexGain_mono (by decide) hU hk (min_le_right b c)).trans
    (he U hU x T hT k hk (.inl ⟨rfl,hlong⟩))

/-- Evaluating a quantitative bound at the Weyl frequency rules out equality at rank j. -/
theorem high_rank_of_volume (hh : HighVolume 3) (ho : SpectralOrder 3) : HighRank3 := by
  obtain ⟨J,c,hJ,hc,hs⟩ := hh
  obtain ⟨n,hn⟩ := exists_nat_gt (weyl 3 * J)
  refine ⟨n+1, by omega, ?_⟩
  intro U hU j hj
  have hw := weyl_pos 3
  have hv := hU.drum.vol_pos
  have hj' : 1 ≤ j := by omega
  have hjp : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  let y := (j : ℝ) / (weyl 3 * vol U)
  let k := y ^ ((3 : ℝ)⁻¹)
  have hy : 0 < y := by unfold y; positivity
  have hk : 0 < k := Real.rpow_pos_of_pos hy _
  have hk3 : k ^ 3 = y := Real.rpow_inv_natCast_pow hy.le (by decide : 3 ≠ 0)
  have hk2 : k ^ 2 = y ^ ((2 : ℝ) / 3) := by
    unfold k
    rw [show (2 : ℝ) / 3 = (3 : ℝ)⁻¹ * (2 : ℕ) by norm_num, Real.rpow_mul hy.le,
      Real.rpow_natCast]
  have hweyl : weyl 3 * vol U * k ^ 3 = j := by
    rw [hk3]
    exact mul_div_cancel₀ _ (mul_pos hw hv).ne'
  have hlarge : J ≤ vol U * k ^ 3 := by
    apply le_of_mul_le_mul_left _ hw
    rw [← mul_assoc, hweyl]
    exact hn.le.trans (by exact_mod_cast (show n ≤ j by omega))
  have hpos := (convexGain_pos (by decide) hU hc hk).trans_le (hs U hU k hk hlarge)
  rw [deficit, hweyl, sub_pos] at hpos
  change y ^ ((2 : ℝ)/3) < _
  rw [← hk2]
  by_contra! hbad
  exact (not_le_of_gt hpos) (by exact_mod_cast rank_le_count hU.drum ho hj' hbad)

/-- Theorem 11.1 with the two internal prerequisites displayed. -/
theorem theorem_11_1 (h₁ : Eccentric 3) (h₉ : UniformSurface 3)
    (hJohn : JohnExistence 3) (hlayer : LayerBound 3) :
    HighVolume 3 ∧ HighRank3 :=
  let hv := high_volume_three h₁ h₉ hJohn hlayer
  ⟨hv, high_rank_of_volume hv (spectralOrder (by decide))⟩

end DrumProof
