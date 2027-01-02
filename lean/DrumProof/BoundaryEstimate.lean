-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.BoundaryIntegral
public import DrumProof.BoundaryTail
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

open Barrier
namespace Boundary

variable {m : ℕ} {ι : Type} {ε : ℝ} {S : Set (E m)}

variable {γ a τ t c R P : ℝ} {hS : MeasurableSet S} {K H : Set (E m)}
    {ν : Measure (E m)} {b : Bump m} {y : ι → E m} {g : Finset ι}

def output (hH : MeasurableSet H) (x : FourierSpace m) :=
  mask hH ((fourierEmbedding m).toContinuousLinearMap.adjoint (hemisphere m x))

/-- The local inequality on the smooth section domain, with a cost in
real linear conditions. The case c = 0 asks for the raw comparison. -/
def LocalBound (hS : MeasurableSet S) (γ a : ℝ) (ν : Measure (E m))
    (hH : MeasurableSet H) (c t R : ℝ) : Prop :=
  ∃ (n : ℕ) (D : sectionSpace hS →ₗ[ℝ] (Fin n → ℝ)), (n : ℝ) ≤ R ∧
    ∀ v ∈ core hS, D v = 0 →
      wallForm γ a ν v ≤ ‖rawOperator hS v‖^2 -
        c*‖output hH ((sectionMetric hS).J v)‖^2 + t*wallControl a ν v^2

def packet (b : Bump m) (y : ι → E m) := fun i => b.vector (y i)

variable [Fintype ι]

def priceMap (b : Bump m) (y : ι → E m) (ε : ℝ) :=
  metric (packet b y) Finset.univ ε

theorem Bump.price_cap (hy : Pairwise fun i j => 2 ≤ dist (y i) (y j))
    (b : Bump m) (hε : 0 < ε) (he : ε ≤ 1/8) : Cap (priceMap b y ε) :=
  (b.subunit hy _).cap hε.le (by linarith)

theorem Bump.price (hy : Pairwise fun i j => 2 ≤ dist (y i) (y j))
    (hε : 0 < ε) (he : ε ≤ 1/8)
    [FiniteDimensional ℝ (LinearMap.range (priceMap b y ε - hemisphere m))]
    (hf : volume S ≠ ⊤) (hin : ∀ i ∈ g, ball (y i) 1 ⊆ S) :
    sectionPrice (priceMap b y ε) hS ≤ π*weyl (m+1)*vol S - ε*b.gain*g.card :=
  boundary_trace_le _ (b.price_cap hy hε he).symm ε (packet b y)
    (metric_pair _ _ _) hS hf hε.le g (fun i hi => b.saving hS (hin i hi))

omit [Fintype ι] in
theorem Bump.conditions (hy : Pairwise fun i j => 2 ≤ dist (y i) (y j))
    (b : Bump m) (hH : MeasurableSet H) (hs : ∀ i ∈ g, ball (y i) 1 ⊆ H)
    (hc : 0 < c) (h : LocalBound hS γ a ν hH c (τ*ε) R ∨
      g = ∅ ∧ LocalBound hS γ a ν hH 0 (τ*ε) R) :
    ∃ (n : ℕ) (D : sectionSpace hS →ₗ[ℝ] (Fin n → ℝ)), (n : ℝ) ≤ R ∧
      ∀ v ∈ core hS, D v = 0 →
        wallForm γ a ν v ≤ ‖rawOperator hS v‖^2 -
          c*⟪form (packet b y) g ((sectionMetric hS).J v),(sectionMetric hS).J v⟫_ℝ +
          τ*ε*wallControl a ν v^2 := by
  rcases h with ⟨n,D,hn,hd⟩ | ⟨rfl,n,D,hn,hd⟩
  · refine ⟨n,D,hn,fun v hv h₀ => (hd v hv h₀).trans ?_⟩
    exact add_le_add (sub_le_sub_left (mul_le_mul_of_nonneg_left (b.collar hy g hH hs _) hc.le)
      _) le_rfl
  refine ⟨n,D,hn,?_⟩
  intro v hv h₀
  simpa only [form,Finset.sum_empty,LinearMap.zero_apply,inner_zero_left,mul_zero,zero_mul]
    using hd v hv h₀

variable [NeZero m] [IsFiniteMeasure ν]

theorem Bump.integrated (b : Bump m)
    (hy : Pairwise fun i j => 2 ≤ dist (y i) (y j))
    (hε : 0 < ε) (he : ε ≤ 1/8) (hτ : 0 < τ) (hc : 0 < c) (hr : ε ≤ c*τ)
    (hf : volume S ≠ ⊤) (hK : MeasurableSet K) (hks : K ⊆ S)
    (htube : volume (tube K 1) ≠ ⊤) (ht : 0 < t) (ht' : t ≤ 1) (hg : γ ≤ 1/4)
    (ha : 1/4 ≤ a) (hν : volume.restrict (S \ K) ≤ ν)
    (hH : MeasurableSet H) (hs : ∀ i ∈ g, ball (y i) 1 ⊆ H)
    (hraw : LocalBound hS γ a ν hH 0 (t/3) P)
    (hgood : LocalBound hS γ a ν hH c (τ*ε) R ∨
      g = ∅ ∧ LocalBound hS γ a ν hH 0 (τ*ε) R) :
    let B := (sectionMetric hS).cut (priceMap b y ε)
    FiniteIndex (core hS) (wallForm γ a ν) B ∧ SummableIndex (core hS) (wallForm γ a ν) B ∧
    2*countIntegral (core hS) (wallForm γ a ν) B ≤
      6*(tubeRate m t (vol (tube K 1)) (vol (S \ K)) + P) + 96*τ*ε*g.card +
      12*R + 48*ε*(Fintype.card ι - g.card : ℝ) := by
  obtain ⟨n,D,hn,hd⟩ := hraw
  have ha' : 0 ≤ a := by linarith
  have hidx := boundary_gain_raw_index (ν := ν) (n := n) hS hf ht hg ha' D (by simp)
    (by simpa only [zero_mul,sub_zero] using hd)
  obtain ⟨hfin,hi,hb⟩ := boundary_tail hS hf hK hks htube ht ht' hg ha hν hidx
  obtain ⟨l,E,hl,hcond⟩ := b.conditions hy hH hs hc hgood
  let q := sectionMetric hS
  have hw (v : sectionSpace hS) (hv : v ∈ core hS) :
      wallForm γ a ν v ≤ ⟪q.cut (hemisphere m) v,v⟫_ℝ ∧
      (0 < wallForm γ a ν v → wallControl a ν v^2 ≤ 3*⟪q.cut (hemisphere m) v,v⟫_ℝ) := by
    have hq : ⟪q.cut (hemisphere m) v,v⟫_ℝ = multiplier f v.val :=
      compress_form (sectionSpace hS).subtypeₗᵢ v (section_integrable hS hf v)
    rw [hq]
    have hu := wall_profile hv (hg.trans (by norm_num)) ha' ν
    exact ⟨hu.1,hu.2.1⟩
  obtain ⟨hf',hi',hb'⟩ := (b.subunit hy Finset.univ).integrated q
    (Finset.subset_univ g) hε he hτ hc hr (fun v hv => (hw v hv).1)
    (fun v hv => (hw v hv).2) E hcond hfin hi
  refine ⟨hf',hi',hb'.trans ?_⟩
  rw [Finset.card_univ,Module.finrank_pi,Fintype.card_fin]
  have hb₀ : countIntegral (core hS) (wallForm γ a ν) (q.cut (hemisphere m)) ≤
      tubeRate m t (vol (tube K 1)) (vol (S \ K)) + n := hb
  linarith only [hb₀,hl,hn]

end Boundary

end DrumProof.Grid.Frequency
