-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.BoundaryEstimate
public import DrumProof.BoundaryPassage
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

open Barrier
namespace Boundary

variable {m : ℕ} {ι : Type} {ε : ℝ} {S : Set (E m)}

open Phase.Channel
variable {γ a τ t c R P : ℝ} {hS : MeasurableSet S} {K H : Set (E m)}
    {ν : Measure (E m)} {b : Bump m} {y : ι → E m} {g : Finset ι}
    {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- Separation of parameters for the two comparisons. -/
structure Tuning (b : Bump m) (ε γ τ c t : ℝ) : Prop where
  eps : 0 < ε
  small : ε ≤ 1/8
  kinetic : 0 ≤ γ
  quarter : γ ≤ 1/4
  tau : 0 < τ
  coeff : 0 < c
  relative : ε ≤ c*τ
  shift : 0 < t
  unit : t ≤ 1
  index : 96*τ ≤ b.gain/4
  band : 8*γ ≤ ε*b.gain/4

theorem Tuning.balance (h : Tuning b ε γ τ c t) {N n r : ℝ} (hn : 0 ≤ n)
    (hs : n ≤ N) (hr : r ≤ N) :
    -(ε*b.gain*n) + 8*γ*r + 96*τ*ε*n + 48*ε*(N-n) ≤
      -(ε*b.gain/2*N) + 50*ε*(N-n) := by
  have he := h.eps.le
  have hf := mul_nonneg he (sub_nonneg.mpr hs)
  linarith only [mul_le_mul_of_nonneg_right h.index (mul_nonneg he hn),
    mul_le_mul_of_nonneg_right h.band (hn.trans hs),
    mul_le_mul_of_nonneg_left hr (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) h.kinetic),
    mul_le_mul_of_nonneg_right b.gain_le hf,hf]

variable [NeZero m]

def errorCost (m : ℕ) [NeZero m] (t γ p v P R : ℝ) :=
  8*γ*bandPrice m*(p+v) + 6*(tubeRate m t p v + P) + 12*R

/-- Speed on a section with an arbitrary list. The same ambient metric
serves all sections. The sublist can be chosen after the section is known. -/
theorem Tuning.interval [Fintype ι] [IsFiniteMeasure ν] (h : Tuning b ε γ τ c t)
    (hy : Pairwise fun i j => 2 ≤ dist (y i) (y j))
    (ho : IsOpen S) (hf : volume S ≠ ⊤) (hk : IsOpen K) (hks : K ⊆ S)
    (htube : volume (tube K 1) ≠ ⊤)
    (ha : 1/4 ≤ a) (hν : volume.restrict (S \ K) ≤ ν)
    (hH : MeasurableSet H) (hs : ∀ i ∈ g, ball (y i) 1 ⊆ H)
    (hin : ∀ i ∈ g, ball (y i) 1 ⊆ S)
    (hraw : LocalBound hS γ a ν hH 0 (t/3) P)
    (hgood : LocalBound hS γ a ν hH c (τ*ε) R ∨
      g = ∅ ∧ LocalBound hS γ a ν hH 0 (τ*ε) R)
    (J : ℝ) {M : ℝ} (hM : 0 ≤ M) (μ : Measure (E m)) [IsFiniteMeasure μ]
    {l : ℝ} (hl : 0 < l) (X Y : V →ₗ[ℝ] sectionSpace hS)
    (hx : ∀ v, X v ∈ core hS) (hy' : ∀ v, Y v ∈ core hS) :
    LimitPassage (traceFamily (priceMap b y ε) ((sectionMetric hS).J.comp X))
      (traceFamily (priceMap b y ε) ((sectionMetric hS).J.comp Y))
      (wallAction γ a ν J M μ l X Y)
      (l * (π*weyl (m+1)*vol S - ε*b.gain/2*Fintype.card ι +
        50*ε*(Fintype.card ι - g.card : ℝ) +
        errorCost m t γ (vol (tube K 1)) (vol (S \ K)) P R +
        4*M*(lowCost m * μ.real univ))) := by
  obtain ⟨hdim,hrank⟩ := metric_rank (packet b y) Finset.univ ε
  let _ : FiniteDimensional ℝ (LinearMap.range (priceMap b y ε - hemisphere m)) := hdim
  have hr : (finrank ℝ (LinearMap.range (priceMap b y ε - hemisphere m)) : ℝ) ≤
      Fintype.card ι := Nat.cast_le.mpr (hrank.trans_eq Finset.card_univ)
  have hprice := Bump.price (b := b) (hS := hS) hy h.eps h.small hf hin
  have hlow (v) : 1/2*⟪hemisphere m v,v⟫_ℝ ≤ ⟪priceMap b y ε v,v⟫_ℝ := by
    have hq : ⟪hemisphere m v,v⟫_ℝ ≤ 2*⟪priceMap b y ε v,v⟫_ℝ :=
      (b.subunit hy _).lower h.eps.le (h.small.trans (by norm_num)) v
    linarith only [hq]
  obtain ⟨hf',hi,hb⟩ := b.integrated hy h.eps h.small h.tau h.coeff h.relative
    hf hk.measurableSet hks htube h.shift h.unit h.quarter ha hν hH hs hraw hgood
  have h₀ := boundary_interval (b.price_cap hy h.eps h.small)
    hlow hf' hi ho hf hk hks htube h.kinetic h.quarter J
    hM μ hl X Y hx hy'
  refine h₀.mono (mul_le_mul_of_nonneg_left ?_ hl.le)
  have h₁ := h.balance (Nat.cast_nonneg _) (Nat.cast_le.mpr g.card_le_univ) hr
  unfold countIntegral at hb
  unfold errorCost
  linarith only [hb,hprice,h₁]

end Boundary

end DrumProof.Grid.Frequency
