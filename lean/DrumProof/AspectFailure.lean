-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.CollapseInputs
public import DrumProof.Eccentric
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.LongSlab
open Set MeasureTheory Real Filter Metric Module
open Grid Grid.Frequency Barrier
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

variable {d : ℕ}

def smallPrice (n : ℕ) : ℝ := 1/((n:ℝ)+1)

theorem smallPrice_pos (n : ℕ) : 0 < smallPrice n := by unfold smallPrice; positivity

theorem smallPrice_le (n : ℕ) : smallPrice n ≤ 1 :=
  div_le_self zero_le_one (le_add_of_nonneg_left (Nat.cast_nonneg _))

def targetRatio (d n : ℕ) := (weyl d - smallPrice n) / (weyl d * (1+smallPrice n)^d)

theorem target_limit (d : ℕ) : Tendsto (targetRatio d) atTop (𝓝 1) := by
  have hs : Tendsto smallPrice atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  change Tendsto (fun i => (weyl d - smallPrice i) / (weyl d * (1+smallPrice i)^d)) atTop (𝓝 1)
  simpa only [Pi.div_def,sub_zero,add_zero,one_pow,mul_one,div_self (weyl_pos d).ne'] using
    (hs.const_sub (weyl d)).div (((hs.const_add 1).pow d).const_mul (weyl d))
      (by simpa using (weyl_pos d).ne')

/-- Increasing the frequency by a vanishing factor passes from the
closed count to the strict trace used by the limit theorem. -/
theorem compare_ratios {V k : ℝ} (hv : 0 < V) (hk : 0 < k) (n : ℕ)
    {p q : ℝ} (hp : weyl d * V * k^d - p < smallPrice n * (V*k^d))
    (hq : p ≤ q) : targetRatio d n ≤
      q / (weyl d * V * ((1+smallPrice n)*k)^d) := by
  have hw := weyl_pos d
  have hs := smallPrice_pos n
  have h₁ : (weyl d-smallPrice n) * (V*k^d) ≤ q := by linarith only [hp,hq]
  rw [targetRatio,div_le_div_iff₀ (by positivity) (by positivity),mul_pow]
  linarith only [mul_le_mul_of_nonneg_right h₁
    (show 0 ≤ weyl d*(1+smallPrice n)^d by positivity)]

def CompactAspect (d : ℕ) : Prop :=
  ∀ K : ℝ, 0 < K → ∃ a H : ℝ, 0 < a ∧ 1 ≤ H ∧
    ∀ U : Set (E d), Body U → ∀ x T, MaxEllipsoid U x T →
    ∀ k : ℝ, 0 < k → 1/(2*d) ≤ k * inradius U → k * inradius U ≤ K →
    ∀ Y : ℝ, (d = 3 ∧ Y = diam U / inradius U) ∨
      Y = T.toLinearMap.singularValues 1 / T.toLinearMap.singularValues (d-1) →
    H ≤ Y → a * (vol U * k^d) ≤ deficit U k

theorem compact_aspect_errors (h : CompactAspect d) : AspectErrors d := by
  intro K hK
  obtain ⟨a,H,ha,hH,hg⟩ := h K hK
  refine ⟨a,1,H,ha,one_pos,hH,?_⟩
  intro U hU x T hT k hk hl hu Y hY D hD hDY
  have hd := zero_lt_one.trans_le (hH.trans hD)
  have hy := hd.trans_le hDY
  have hv := hU.drum.vol_pos
  exact (hg U hU x T hT k hk hl hu Y hY (hD.trans hDY)).trans
    (le_add_of_nonneg_right (by positivity))

/-- A failed uniform estimate supplies a sequence at compact normalized
frequency with aspect diverging and normalized deficits tending to zero
from above or already nonpositive. -/
theorem aspect_failure (h : ¬ CompactAspect d) :
    ∃ (K : ℝ) (U : ℕ → Set (E d)) (x : ℕ → E d) (T : ℕ → E d ≃ₗ[ℝ] E d)
      (k Y : ℕ → ℝ), 0 < K ∧
      (∀ i, Body (U i)) ∧ (∀ i, MaxEllipsoid (U i) (x i) (T i)) ∧
      (∀ i, 0 < k i) ∧ (∀ i, 1/(2*d) ≤ k i * inradius (U i)) ∧
      (∀ i, k i * inradius (U i) ≤ K) ∧
      (∀ i, (d = 3 ∧ Y i = diam (U i) / inradius (U i)) ∨
        Y i = (T i).toLinearMap.singularValues 1 / (T i).toLinearMap.singularValues (d-1)) ∧
      Tendsto Y atTop atTop ∧ (∀ i, deficit (U i) (k i) < smallPrice i * (vol (U i) * k i^d)) := by
  unfold CompactAspect at h
  push Not at h
  obtain ⟨K,hK,h⟩ := h
  have h₁ (i : ℕ) := h (smallPrice i) ((i:ℝ)+1) (smallPrice_pos i)
    (le_add_of_nonneg_left (Nat.cast_nonneg _))
  choose U hu x T hT k hk hl hr Y hy hy' hg using h₁
  exact ⟨K,U,x,T,k,Y,hK,hu,hT,hk,hl,hr,hy,tendsto_atTop_mono
    (fun i => (le_add_of_nonneg_right zero_le_one).trans (hy' i)) tendsto_natCast_atTop_atTop,hg⟩

end DrumProof.LongSlab
