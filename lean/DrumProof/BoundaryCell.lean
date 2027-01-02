-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.BoundarySelected
public import DrumProof.BoundaryAverage
public import DrumProof.BoundarySlabCost
public import DrumProof.BoundaryFine
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

namespace Boundary
open Phase.Channel
open scoped symmDiff
variable {d : ℕ} [NeZero (d-1)] {F : Set (E d)} {e : E d} {f : Frame e}
    {γ τ t c r w η δ κ ε ℓ x y s : ℝ} {b : Bump (d-1)}
    {V : Submodule ℝ (E d → ℝ)} [FiniteDimensional ℝ V]

omit [NeZero (d-1)] in
theorem switch {ι : Type} [Fintype ι] {u : ι → E (d-1)}
    {J z a : ℝ} {L : Mask.Coordinates V} {hv : V ≤ testFunctions F}
    (h : TrialSegment f hv (priceMap b u ε) ∅ γ (1/4) 1 J L z x y a)
    (hu : Pairwise fun i j => 2 ≤ dist (u i) (u j))
    (he : 0 < ε) (he' : ε ≤ 1/8) :
    TrialSegment f hv (hemisphere (d-1)) ∅ γ (1/4) 1 J L z x y
      (a + 4*ε*Fintype.card ι) := by
  apply h.packets (b.price_cap hu he he') he.le (he'.trans (by norm_num))
    (fun i => innerₗ _ (b.vector (u i)))
  · exact metric_pair _ _ _
  intro x
  have hm := b.subunit hu Finset.univ x
  rwa [value] at hm

/-- Credit the representative section, charge its discrepancy, then
remove both the packet list and the choice of representative. -/
theorem AtRadius.cell (h : AtRadius b w δ η ε γ τ c t κ r)
    (hF : Drum F) (hb : Bornology.IsBounded F) (f : Frame e) (he : ‖e‖ = 1)
    (hconv : ∀ᵐ u, Convex ℝ (sectionAt F f u)) (hs : ∀ u, sectionAt F f u ⊆ ball 0 r)
    (hv : V ≤ testFunctions F) (L : Mask.Coordinates V) {z : ℝ} (hz : 0 < z)
    (J : ℝ) (hℓ : 0 < ℓ) (hmin : 16 ≤ b.gain*ℓ)
    (hxy : x < y) (hlo : ℓ ≤ y-x) (hhi : y-x ≤ 2*ℓ) :
    let A := credit (d-1) ε b.gain r w
    let B := penalty (d-1) ε w
    TrialSegment f hv (hemisphere (d-1)) ∅ γ (1/4) 1 J L z x y
      (∫ u in Ioc x y, (π*weyl d-A)*vol (sectionAt F f u) +
        B/ℓ * axialWindow F f (2*ℓ) u + (2*A*(δ*r^(d-1)) + η*r^(d-1-1))) := by
  intro A B
  have hm := Nat.one_le_iff_ne_zero.mpr (NeZero.ne (d-1))
  have hd : d-1+1 = d := by omega
  have hw : 0 < w := by linarith only [h.width]
  have hr := hw.trans_le h.enough
  have hB : 0 ≤ B := (penalty_pos _ h.tune.eps hw).le
  obtain ⟨u,_,hu,hu'⟩ := boundary_average f hF hb he (A := A)
    (C := 2*A*(δ*r^(d-1)) + η*r^(d-1-1)) (W := π*weyl d) hxy hlo hhi hℓ hB hconv
  obtain ⟨n,p,hp,hn,hsec⟩ := h.selected (hs u) (Slice.open_section hF.1 f u) hu
  have hi := boundary_slab_cost_integrableOn hF.1 hb f he u B ε b.gain x y
    (η*r^(d-1-1)) (π*weyl d) n
  have hpay := boundary_slab_cost hm hF.1 hb f he u (η*r^(d-1-1)) (π*weyl d)
    hw hr h.tune.eps b.gain_pos (hmin.trans (mul_le_mul_of_nonneg_left hlo b.gain_pos.le)) hn
  have hfine := boundary_fine hF.1 hb f he hv L hz h.tune.kinetic h.tune.quarter
    J hxy hi (priceMap b p ε)
  have hstep : TrialSegment f hv (priceMap b p ε) ∅ γ (1/4) 1 J L z x y
      (∫ v in Ioc x y, π*weyl d*vol (sectionAt F f v) + B*vol (sectionAt F f v ∆ sectionAt F f u) -
        ε*b.gain/2*n + η*r^(d-1-1)) := by
    apply hfine
    filter_upwards [hconv] with v hcv
    intro hS l hl X Y hx hy
    have h₀ := hsec _ (hs v) (Slice.open_section hF.1 f v) hcv V hS J l hl X Y hx hy
    rw [hd] at h₀
    exact h₀
  refine (switch hstep hp h.tune.eps h.tune.small).mono ?_
  rw [Fintype.card_fin]
  exact hpay.trans hu'

end Boundary

end DrumProof.Grid.Frequency
