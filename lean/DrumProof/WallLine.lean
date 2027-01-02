-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.WallSection
public import DrumProof.StationaryBound
public import DrumProof.TrialChain
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

open Barrier Phase.Channel Module

variable {d m : ℕ} {t η : ℝ} {F Z : Set (E d)} {e : E d}
    {V : Submodule ℝ (E d → ℝ)} {M τ l s : ℝ}

def priceLine [NeZero (d-1)] (F : Set (E d)) (f : Frame e) (A l s : ℝ)
    (g : SlabScale (d-1) t η) (w : WallSection (d-1) t η) :=
  (s-l)*(w.u + A*t*logCost (d-1+3) t*w.p + bufferRate t*w.c) +
    g.move*openingVolume F f l s w + A*logCost (d-1+3) t*w.p

/-- Each slab costs one rank allowance on top of its speed and the
integrated opening term. The coefficient A is fixed before both scales. -/
theorem wall_line (d : ℕ) [NeZero (d-1)] :
    ∃ A : ℝ, 0 < A ∧ ∀ {t η : ℝ}, 0 < t → t ≤ 1/250 → 0 < η →
    ∀ (g : SlabScale (d-1) t η) (w : WallSection (d-1) t η),
    ∀ {F Z : Set (E d)} {e : E d} {V : Submodule ℝ (E d → ℝ)} [FiniteDimensional ℝ V],
    IsOpen F → Bornology.IsBounded F → ∀ f : Frame e, ‖e‖ = 1 →
    BoxUnion Z → ∀ {M : ℝ}, 0 < M → ∀ J : ℝ, ∀ hv : V ≤ testFunctions F,
    ∀ L : Mask.Coordinates V, ∀ {τ l s : ℝ}, 0 < τ → l < s →
    TrialSegment f hv (hemisphere (d-1)) Z (t^5) g.b M J L τ l s
      (priceLine F f A l s g w + potentialCost (d-1) t M * volumePrice Z f l s) := by
  obtain ⟨C,hC,h⟩ := slab_metric (d-1)
  obtain ⟨B,hB,hb⟩ := stationary_bound (d-1) hC
  refine ⟨B+π*C,by positivity,?_⟩
  intro t η ht ht' hη g w F Z e V _ hF hF' f he hz M hm J hv L τ l s hτ hl
  obtain ⟨q⟩ := h ht ht' w.nonneg w.volFinite w.largeTube w.pWall w.data
  have h₀ := slab_trial g q ht ht' hη w.volFinite w.coreOpen w.bounded w.margin w.smallTube
    w.unit w.edges hF hF' f he hz hm J hv L hτ hl
  refine (h₀.slab q.cap).mono ?_
  have h₁ := hb (u := w.u) (c := w.c) ht ht' (vol_nonneg _) w.pCore
  have h₂ : 0 ≤ logCost (d-1+3) t := zero_le_one.trans (logCost_ge_one _ _)
  have h₃ : 0 ≤ π*C*t*logCost (d-1+3) t*w.p := by have := w.nonneg; positivity
  unfold priceLine slabPrice openingVolume
  linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hl.le),
    mul_le_mul_of_nonneg_left q.rank pi_pos.le,
    mul_nonneg (sub_nonneg.mpr hl.le) h₃, mul_nonneg hB.le (mul_nonneg h₂ w.nonneg)]

/-- Varying transverse sections with an arbitrary finite list of coarse
slabs. The scale, geometric coefficient and measure of the openings
are independent of the local potential strength. -/
theorem wall_count (d : ℕ) [NeZero (d-1)] :
    ∃ A : ℝ, 0 < A ∧ ∀ {t η : ℝ}, 0 < t → t ≤ 1/250 → 0 < η →
    ∀ g : SlabScale (d-1) t η, ∀ M : ℝ, 0 < M → ∃ D : ℝ, 0 ≤ D ∧
    ∀ {F Z : Set (E d)} {e : E d} {V : Submodule ℝ (E d → ℝ)},
      IsOpen F → Bornology.IsBounded F → ∀ f : Frame e, ‖e‖ = 1 → BoxUnion Z →
      Negative F Z M V → ∀ {n : ℕ} (a : ℕ → ℝ),
      (∀ i < n, a i < a (i+1)) → a 0 < a n →
      (∀ x, (sectionAt F f x).Nonempty → x ∈ Ioo (a 0) (a n)) →
      ∀ w : ℕ → WallSection (d-1) t η, π * finrank ℝ V ≤
        (∑ i ∈ Finset.range n, priceLine F f A (a i) (a (i+1)) g (w i)) + D*vol Z := by
  obtain ⟨A,hA,h⟩ := wall_line d
  refine ⟨A,hA,?_⟩
  intro t η ht ht' hη g M hm
  obtain ⟨J,hJ,hcut⟩ := cutoff_exists ht hm
  have hp : 0 ≤ potentialCost (d-1) t M := localRate_nonneg _ (by positivity) (by positivity)
  refine ⟨potentialCost (d-1) t M + potentialRate d M (t^5) J,by unfold potentialRate; positivity,?_⟩
  intro F Z e V hF hb f he hz hv n a ha hspan hdom w
  let _ := hv.1
  exact trial_chain f he hz hv (by positivity) g.bpos hm hJ hcut a ha hspan hdom
    (fun i => priceLine F f A (a i) (a (i+1)) g (w i)) hp
    (fun i hi L τ hτ => h ht ht' hη g (w i) hF hb f he hz hm J hv.2.1 L hτ (ha i hi))

end DrumProof.Grid.Frequency
