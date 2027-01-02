-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.BoundaryParameters
public import DrumProof.BoundaryCenters
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

open Barrier
namespace Boundary

variable {m : ℕ} {ι : Type} {ε : ℝ} {S : Set (E m)}

open LongSlab Phase.Channel
variable [NeZero m] {γ τ t c r w η δ κ : ℝ} {b : Bump m}

/-- Data uniform over a whole ball of sections, with threshold δ r^m
for the stronger comparison. -/
structure AtRadius (b : Bump m) (w δ η ε γ τ c t κ r : ℝ) : Prop where
  tune : Tuning b ε γ τ c t
  width : 4 ≤ w
  enough : w ≤ r
  threshold : 0 < δ
  layer (S : Set (E m)) : S ⊆ ball 0 r → IsOpen S → Convex ℝ S →
    vol S - vol (innerLayer S (w/2)) ≤ δ*r^m
  error (S : Set (E m)) : S ⊆ ball 0 r → IsOpen S → Convex ℝ S →
    errorCost m t γ (vol (tube S 1)) 0 (κ*r^(m-1)) (κ*r^(m-1)) ≤ η*r^(m-1)
  raw (S : Set (E m)) : S ⊆ ball 0 r → ∀ ho : IsOpen S, Convex ℝ S →
    LocalBound ho.measurableSet γ (1/4) 0 (tube_measurable S (3*w)) 0 (t/3) (κ*r^(m-1))
  collar (S : Set (E m)) : S ⊆ ball 0 r → ∀ ho : IsOpen S, Convex ℝ S →
    LocalBound ho.measurableSet γ (1/4) 0 (tube_measurable S (3*w)) 0 (τ*ε) (κ*r^(m-1))
  good (S : Set (E m)) : S ⊆ ball 0 r → ∀ ho : IsOpen S, Convex ℝ S → δ*r^m ≤ vol S →
    LocalBound ho.measurableSet γ (1/4) 0 (tube_measurable S (3*w)) c (τ*ε) (κ*r^(m-1))

theorem prepare (b : Bump m) (hmono : SurfaceMono m) (hco : ParallelCoarea m)
    (ha : InballArea m) (hraw : Raw m) (hgain : Gain m) (hw : 4 ≤ w) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ η : ℝ, 0 < η → ∃ γ τ c t κ r₀ : ℝ,
      0 < γ ∧ 0 < r₀ ∧ ∀ r : ℝ, r₀ ≤ r → AtRadius b w δ η ε γ τ c t κ r := by
  have hm := Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  obtain ⟨τ,c,ε,hτ,hc,hε,he,hr,hp,hG⟩ := tune_packet b hgain hw hδ
  refine ⟨ε,hε,?_⟩
  intro η hη
  obtain ⟨C,hC,hB⟩ := boundary_tube hm hmono hco ha
  obtain ⟨t,γ,κ,ht,ht',hg,hg',hgt,hκ,herr⟩ := choose_error (m := m) hC
    (show 0 < min (ε*b.gain/32) (τ*ε/2) from lt_min
      (div_pos (mul_pos hε b.gain_pos) (by norm_num)) (by positivity)) hη
  obtain ⟨r₁,_,h₁⟩ := hraw w hw (t/6) (by positivity) κ hκ
  obtain ⟨r₂,_,h₂⟩ := hraw w hw (τ*ε/2) (by positivity) κ hκ
  obtain ⟨r₃,_,h₃⟩ := hG κ hκ
  have hwp : 0 < w := by linarith
  refine ⟨γ,τ,c,t,κ,max w (max (C*w/δ) (max r₁ (max r₂ r₃))),hg,
    hwp.trans_le (le_max_left _ _),?_⟩
  intro r hr₀
  simp only [max_le_iff] at hr₀
  obtain ⟨hwr,hcr,hr₁,hr₂,hr₃⟩ := hr₀
  have hrp := hwp.trans_le hwr
  have htune : Tuning b ε γ τ c t := ⟨hε,he,hg.le,by linarith,hτ,hc,hr,ht,ht',hp,
    by linarith only [hg'.trans (min_le_left _ _)]⟩
  refine ⟨htune,hw,hwr,hδ,?_,?_,?_,?_,?_⟩
  · intro S hs ho hc
    refine (hB hwp hwr hs ho hc).2.trans ?_
    rw [← mul_pow_sub_one (Nat.ne_of_gt hm) r,← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hδ).mp hcr |>.trans_eq (mul_comm _ _))
      (by positivity)
  · intro S hs ho hc
    exact herr _ _ (vol_nonneg _) ((hB zero_lt_one (by linarith) hs ho hc).1.trans_eq
      (by rw [mul_one])) hrp
  · intro S hs ho hc
    exact LocalBound.weaken _ (h₁ r hr₁ S hs ho hc (by simpa using vol_nonneg S))
      (by norm_num) hg.le (by linarith)
  · intro S hs ho hc
    exact LocalBound.weaken _ (h₂ r hr₂ S hs ho hc (by simpa using vol_nonneg S))
      (by norm_num) hg.le (by linarith only [hg'.trans (min_le_right _ _)])
  intro S hs ho hc h
  exact LocalBound.weaken _ (h₃ r hr₃ S hs ho hc h) (by norm_num) hg.le
    (by linarith only [hg'.trans (min_le_right _ _)])

end Boundary

end DrumProof.Grid.Frequency
