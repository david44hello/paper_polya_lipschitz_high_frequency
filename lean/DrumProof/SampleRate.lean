-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.SectionPassage
public import DrumProof.AffineIntegral
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Sample
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

open Module Phase ProjectionLoss

variable {ε q r γ k A mask bulk N bad p ρ : ℝ}
    (a : Sample ε q r A mask bulk N bad p)
    (b : a.u.Enlargement a.nodes k γ ρ)

theorem rate_bound (hε : ε ≤ 1/8) (hq : q ≤ 1/2) (hr : r ≤ q/4)
    (hγ : 0 < γ) (hγ' : γ ≤ 1/8) (hk : 0 ≤ k) (ha : 0 ≤ A) (hp : 0 ≤ p) :
    b.data.phaseRate ≤ bulk - gain ε q r γ A mask * N + bad + 13*A*p +
      (4*k*a.u.c + 6*ρ*finrank ℝ b.U) - charge A mask N p := by
  have hc := b.coordinates a.regular
  have hs := b.data.speed hε hq hr hγ hk
    (b.data.lower_of_coordinates hc hε hγ hγ')
  have hm := b.data.coordinate_cost hc hε hγ hγ'
  have hn : (finrank ℝ b.data.X.carrier : ℝ) = N := a.count
  rw [hn] at hs
  have hw : 2*γ*b.data.w ≤ A*p := by
    have hb : b.data.w ≤ A*p := a.band_bound
    linarith only [mul_le_mul_of_nonneg_left hb hγ.le,
      mul_le_mul_of_nonneg_right (show 2*γ ≤ 1 by linarith) (mul_nonneg ha hp)]
  have ht : b.data.t ≤ bulk + A*p := a.raw_bound
  have hb : (b.data.bad.card : ℝ) ≤ bad := a.partial_bound
  have hi : b.data.tail ≤ A*(p+mask*N) := a.tail_bound
  have hz : (b.data.Z : ℝ) ≤ A*(p+mask*N) := a.conditions
  change b.data.phaseRate ≤ bulk - gain ε q r γ A mask * N + bad + 13*A*p +
    (4*k*b.data.c + 6*b.data.ρ*finrank ℝ b.data.U) - charge A mask N p
  unfold SectionData.phaseRate gain charge
  linarith only [hs,hm,ht,hb,hw,hi,hz]

end DrumProof.Grid.Sample
