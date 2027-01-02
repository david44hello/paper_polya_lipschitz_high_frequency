-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.BoundaryRadius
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
open scoped symmDiff
variable [NeZero m] {γ τ t c r w η δ κ : ℝ} {b : Bump m}

def penalty (m : ℕ) (ε w : ℝ) := 100*ε/(packVolume m*(w/8)^m)

def credit (m : ℕ) (ε p r w : ℝ) := ε*p/4/(4*(r/w)*(packVolume m*(8*w)^m))

theorem penalty_pos (m : ℕ) (he : 0 < ε) (hw : 0 < w) : 0 < penalty m ε w := by
  have := pack_pos m
  unfold penalty
  positivity

/-- A fixed anchor produces a single packet list valid on all the
sections in its cell, priced using the symmetric difference. -/
theorem AtRadius.selected (h : AtRadius b w δ η ε γ τ c t κ r)
    {K : Set (E m)} (hK : K ⊆ ball 0 r) (ho : IsOpen K) (hc : Convex ℝ K) :
    ∃ (n : ℕ) (y : Fin n → E m), (Pairwise fun i j => 2 ≤ dist (y i) (y j)) ∧
      vol K - 2*(δ*r^m) ≤ 4*(r/w)*n*(packVolume m*(8*w)^m) ∧
      ∀ (S : Set (E m)), S ⊆ ball 0 r → IsOpen S → Convex ℝ S →
      ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
        (hS : MeasurableSet S) (J l : ℝ), 0 < l →
      ∀ X Y : V →ₗ[ℝ] sectionSpace hS, (∀ v, X v ∈ core hS) → (∀ v, Y v ∈ core hS) →
      LimitPassage (traceFamily (priceMap b y ε) ((sectionMetric hS).J.comp X))
        (traceFamily (priceMap b y ε) ((sectionMetric hS).J.comp Y))
        (wallAction γ (1/4) 0 J 3 0 l X Y)
        (l*(π*weyl (m+1)*vol S + penalty m ε w*vol (S ∆ K) -
          ε*b.gain/2*n + η*r^(m-1))) := by
  have hw : 0 < w := by linarith only [h.width]
  have hr := hw.trans_le h.enough
  have hm := Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  obtain ⟨n,y,hy,hn,hg⟩ := boundary_centers hm h.width h.enough
    (mul_pos h.threshold (pow_pos hr m)) hK ho hc (h.layer K hK ho hc)
  refine ⟨n,y,hy,hn,?_⟩
  intro S hs hoS hcS V _ _ _ hS J l hl X Y hx hy'
  have hf : volume S ≠ ⊤ := measure_ne_top_of_subset hs measure_ball_lt_top.ne
  obtain ⟨g,hg₀,hin,hnear,hbad⟩ := hg S hoS hcS hf
  have htube : volume (tube S 1) ≠ ⊤ := by
    rw [coarseTube_eq]
    exact ((isBounded_ball.subset hs).closure.subset
      frontier_subset_closure).thickening.measure_lt_top.ne
  have hg' := hg₀.imp (h.good S hs hoS hcS) (fun he => And.intro he (h.collar S hs hoS hcS))
  have hj := h.tune.interval hy hoS hf hoS Subset.rfl htube le_rfl
    (show volume.restrict (S \ S) ≤ (0 : Measure (E m)) by simp)
    (tube_measurable S (3*w)) hnear hin (h.raw S hs hoS hcS) hg' J
    (by norm_num : (0:ℝ) ≤ 3) 0 hl X Y hx hy'
  refine hj.mono (mul_le_mul_of_nonneg_left ?_ hl.le)
  have hp : 0 < packVolume m*(w/8)^m := mul_pos (pack_pos m) (by positivity)
  have hpay : 50*ε*(n-g.card : ℝ) ≤ penalty m ε w * vol (S ∆ K) := by
    rw [penalty,div_mul_eq_mul_div,le_div_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_left hbad h.tune.eps.le]
  rw [Fintype.card_fin,Set.sdiff_self,show vol (∅ : Set (E m)) = 0 by simp [vol],
    show (0 : Measure (E m)).real univ = 0 by simp [Measure.real],mul_zero,mul_zero,add_zero]
  linarith only [hpay,h.error S hs hoS hcS]

end Boundary

end DrumProof.Grid.Frequency
