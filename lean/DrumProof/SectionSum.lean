-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.PacketWeight
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid
open Module Phase MeasureTheory Set Real
open scoped InnerProductSpace

/-- Section estimates before collecting the row losses. The error accounts for
projection and the low band, with the kinetic contribution computed in metric coordinates. -/
structure Matches {V : Type} [AddCommGroup V] [Module ℝ V]
    {b c : Boundary V} {I : Segment b c} (s : IntervalData I)
    (ε q r γ k A mask bulk N bad p width extra : ℝ) where
  dimension : ℕ
  sectionData : SectionData ε q r k dimension
  size : s.dimension = dimension
  length_eq : s.length = width
  coordinates : sectionData.Coordinates γ
  metric_eq : (Matrix.trace s.M).re = (Matrix.trace sectionData.metricMatrix).re
  perturbation : ℝ
  budget : 6*sectionData.ρ*finrank ℝ sectionData.U + 4*k*sectionData.c + perturbation ≤ extra
  correction_bound : (Matrix.trace s.C).re ≤ (Matrix.trace (correction sectionData.defect)).re + perturbation
  count : (finrank ℝ sectionData.X.carrier : ℝ) = N
  partial_bound : (sectionData.bad.card : ℝ) ≤ bad
  raw_bound : sectionData.t ≤ bulk + A*p
  band_bound : sectionData.w ≤ A*p
  tail_bound : sectionData.tail ≤ A*(p + mask*N)
  conditions : (sectionData.Z : ℝ) ≤ A*(p + mask*N)

def gain (ε q r γ A mask : ℝ) := netGain ε q r γ - 11*A*mask

def charge (A mask N p : ℝ) := A*(p+mask*N)

variable {V : Type} [AddCommGroup V] [Module ℝ V]
    {ε q r γ k A mask bulk N bad p width extra : ℝ}

theorem Matches.advance_le {b c : Boundary V} {I : Segment b c} {s : IntervalData I}
    (h : Matches s ε q r γ k A mask bulk N bad p width extra)
    (hε : ε ≤ 1/8) (hq : q ≤ 1/2) (hr : r ≤ q/4) (hγ : 0 < γ) (hγ' : γ ≤ 1/8)
    (hk : 0 ≤ k) (ha : 0 ≤ A) (hp : 0 ≤ p) :
    s.advance ≤ width * (bulk - gain ε q r γ A mask * N + bad + 13*A*p + extra -
      charge A mask N p) := by
  have hs := h.sectionData.speed hε hq hr hγ hk
    (h.sectionData.lower_of_coordinates h.coordinates hε hγ hγ')
  have hmetric := h.sectionData.coordinate_cost h.coordinates hε hγ hγ'
  rw [h.count] at hs
  rw [IntervalData.advance,h.length_eq,h.metric_eq]
  apply mul_le_mul_of_nonneg_left _ (h.length_eq ▸ s.pos.le : 0 ≤ width)
  unfold gain charge
  have hw : 2*γ*h.sectionData.w ≤ A*p := by
    linarith only [mul_le_mul_of_nonneg_left h.band_bound hγ.le,
      mul_le_mul_of_nonneg_right (show 2*γ ≤ 1 by linarith) (mul_nonneg ha hp)]
  linarith only [hs,hmetric,h.correction_bound,h.budget,hw,h.tail_bound,h.conditions,h.raw_bound,h.partial_bound]

/-- A chain on trials obeying m linear conditions, before passing to the limit.
There is no hypothesis on the dimension of the retained trial space. -/
structure Retained (V : Type) [AddCommGroup V] [Module ℝ V] (n : ℕ) where
  m : ℕ
  test : V →ₗ[ℝ] (Fin m → ℝ)
  b : ℕ → Boundary (LinearMap.ker test)
  I : ∀ j, Segment (b j) (b (j+1))
  first : finrank ℝ (b 0).space = 0
  last : ∀ v, (b 0).value v ≤ (b n).value v
  negative : ∀ v : LinearMap.ker test, v ≠ 0 →
    (∑ j ∈ Finset.range n, (I j).energy v) < 0
  equal : ∀ j < n, (b (j+1)).metric.form =
    (I j).terminal.metric.form.comp (I j).opening (I j).opening

namespace Retained
variable [FiniteDimensional ℝ V] {n : ℕ} (g : Retained V n)

theorem transfer (cost : ℕ → ℝ)
    (h : ∀ j < n, ∃ s : IntervalData (g.I j), s.advance ≤ cost j) :
    π * finrank ℝ V ≤ π * g.m + ∑ j ∈ Finset.range n, cost j := by
  have hzero (j) (hj : j < n) : (g.I j).cost = 0 := by
    have hz : (g.b (j+1)).metric.form -
        (g.I j).terminal.metric.form.comp (g.I j).opening (g.I j).opening = 0 :=
      sub_eq_zero.mpr (g.equal j hj)
    rw [Segment.cost,hz]
    simp
  have ht := regular_transfer n g.b g.I cost h g.first g.last g.negative
  have he : (∑ j ∈ Finset.range n, (cost j + (g.I j).cost)) =
      ∑ j ∈ Finset.range n, cost j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hzero _ (Finset.mem_range.mp hj),add_zero]
  rw [he] at ht
  have hr : finrank ℝ (LinearMap.range g.test) ≤ g.m := by
    simpa [Module.finrank_pi] using Submodule.finrank_le (LinearMap.range g.test)
  rw [← g.test.finrank_range_add_finrank_ker,Nat.cast_add,mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hr) pi_pos.le) ht

theorem sum_bound (width base num count geom err : ℕ → ℝ)
    (hε : ε ≤ 1/8) (hq : q ≤ 1/2) (hr : r ≤ q/4) (hγ : 0 < γ) (hγ' : γ ≤ 1/8)
    (hk : 0 ≤ k) (ha : 0 ≤ A) (hp : ∀ i < n, 0 ≤ geom i)
    (h : ∀ j < n, ∃ s : IntervalData (g.I j), Nonempty
      (Matches s ε q r γ k A mask (base j) (num j) (count j) (geom j) (width j) (err j)))
    {cost : ℝ}
    (hc : π * g.m + (∑ j ∈ Finset.range n, width j * err j) ≤
      cost + ∑ j ∈ Finset.range n, width j * charge A mask (num j) (geom j)) :
    π * finrank ℝ V ≤ cost + ∑ j ∈ Finset.range n, width j *
      (base j - gain ε q r γ A mask * num j + count j + 13*A*geom j) := by
  let v := fun j => base j - gain ε q r γ A mask * num j + count j + 13*A*geom j
  let b := fun j => charge A mask (num j) (geom j)
  have ht : ∀ j < n, ∃ s : IntervalData (g.I j),
      s.advance ≤ width j * (v j + err j - b j) := by
    intro j hj
    obtain ⟨s,⟨hs⟩⟩ := h j hj
    exact ⟨s,hs.advance_le hε hq hr hγ hγ' hk ha (hp j hj)⟩
  have hu := g.transfer (fun j => width j * (v j + err j - b j)) ht
  simp only [mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib] at hu
  change π * g.m + (∑ j ∈ Finset.range n, width j * err j) ≤
    cost + ∑ j ∈ Finset.range n, width j * b j at hc
  change π * finrank ℝ V ≤ cost + ∑ j ∈ Finset.range n, width j * v j
  linarith only [hu,hc]

end Retained
end DrumProof.Grid
