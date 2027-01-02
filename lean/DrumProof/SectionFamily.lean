-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.SectionEnlargement
public import DrumProof.MeshTransfer
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid
open Module Filter Phase MeasureTheory Set Real
open scoped InnerProductSpace Topology

variable {ε q r γ k A mask : ℝ} {n : ℕ} {V : Type} [AddCommGroup V] [Module ℝ V]

/-- A section taken before finite enlargement. Only the nodal slices need to belong
to the given finite span. No admissible eigenvectors in the form domain are required. -/
structure Sample (ε q r A mask bulk N bad p : ℝ) where
  u : SectionBase ε q r
  regular : u.Regular
  nodes : Submodule ℝ u.Y.carrier
  [finite : FiniteDimensional ℝ nodes]
  withinDomain : nodes ≤ u.domain
  count : (finrank ℝ u.X.carrier : ℝ) = N
  partial_bound : (u.bad.card : ℝ) ≤ bad
  raw_bound : u.t ≤ bulk + A*p
  band_bound : u.w ≤ A*p
  tail_bound : (∫ s in Ioi (0:ℝ), (shifted u.domain u.L u.p.raw s : ℝ)) ≤ A*(p+mask*N)
  conditions : (u.Z : ℝ) ≤ A*(p+mask*N)

attribute [instance] Sample.finite

/-- Relating the regularized differential system to the section. Only an upper
bound on the change of the correction trace is needed near a singular endpoint. -/
structure Corresponds {b c : Boundary V} {I : Segment b c} (s : IntervalData I)
    {bulk N bad p ρ : ℝ} {u : Sample ε q r A mask bulk N bad p}
    (a : u.u.Enlargement u.nodes k γ ρ) (width η : ℝ) : Prop where
  length : s.length = width
  size : s.dimension = finrank ℝ a.U
  metric : (Matrix.trace s.M).re = (Matrix.trace a.data.metricMatrix).re
  defect : (Matrix.trace s.C).re ≤ (Matrix.trace (correction a.defect)).re + η

theorem Corresponds.matches_data {b c : Boundary V} {I : Segment b c}
    {s : IntervalData I} {bulk N bad p ρ width η : ℝ} {u : Sample ε q r A mask bulk N bad p}
    {a : u.u.Enlargement u.nodes k γ ρ} (h : Corresponds s (u := u) a width η)
    (hd : ρ * finrank ℝ a.U < η) :
    Nonempty (Matches s ε q r γ k A mask bulk N bad p width (4*k*u.u.c + 7*η)) := by
  refine ⟨⟨_,a.data,h.size,h.length,a.coordinates u.regular,h.metric,η,?_,h.defect,
    u.count,u.partial_bound,u.raw_bound,u.band_bound,u.tail_bound,u.conditions⟩⟩
  change 6*ρ*finrank ℝ a.U + 4*k*u.u.c + η ≤ _
  linarith

/-- A finite collection of sampled sections with the same regularization. The choice
of that regularization and all the enlarged spaces is part of the proof. -/
def Family (V : Type) [AddCommGroup V] [Module ℝ V] (n : ℕ)
    (ε q r γ k A mask cost : ℝ) (width bulk N bad p : ℕ → ℝ) : Prop :=
  ∃ u : ∀ j : Fin n, Sample ε q r A mask (bulk j) (N j) (bad j) (p j),
    ∀ᶠ ρ in 𝓝[>] (0:ℝ),
      ∀ a : ∀ j, (u j).u.Enlargement (u j).nodes k γ ρ, ∀ η : ℝ, 0 < η →
      ∃ g : Retained V n,
        (∀ j : Fin n, ∃ s : IntervalData (g.I j), Corresponds s (u := u j) (a j) (width j) η) ∧
        π*g.m + (∑ j : Fin n, width j * (4*k*(u j).u.c)) ≤
          cost + ∑ j : Fin n, width j * charge A mask (N j) (p j)

theorem Family.build {width bulk N bad p : ℕ → ℝ} {cost : ℝ}
    (h : Family V n ε q r γ k A mask cost width bulk N bad p)
    (he : ε ≤ 1/8) (hg : 0 < γ) (hg' : γ ≤ 1/8) (hw : ∀ i < n, 0 < width i)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (g : Retained V n) (err : ℕ → ℝ),
    (∀ j < n, ∃ s : IntervalData (g.I j), Nonempty
      (Matches s ε q r γ k A mask (bulk j) (N j) (bad j) (p j) (width j) (err j))) ∧
    π * g.m + (∑ j ∈ Finset.range n, width j * err j) ≤
      cost + δ + ∑ j ∈ Finset.range n, width j * charge A mask (N j) (p j) := by
  obtain ⟨u,hu⟩ := h
  let T := ∑ j : Fin n, width j
  have ht : 0 ≤ T := Finset.sum_nonneg fun i _ => (hw _ i.isLt).le
  let η := δ / (7 * (T+1))
  have hη : 0 < η := by unfold η; positivity
  have hcost : T*(7*η) ≤ δ := by
    have hh : η * (7*(T+1)) = δ := div_mul_cancel₀ _ (by positivity)
    linarith
  have ha : ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ i : Fin n,
      ∃ a : (u i).u.Enlargement (u i).nodes k γ ρ, ρ * finrank ℝ a.U < η :=
    eventually_all.mpr fun i => SectionBase.enlarge (u i).regular he hg hg' (u i).withinDomain k hη
  obtain ⟨ρ,hr,hr'⟩ := (ha.and hu).exists
  choose a hdim using hr
  obtain ⟨g,hg₁,hg₂⟩ := hr' a η hη
  let err (j : ℕ) := if h : j < n then 4*k*(u ⟨j,h⟩).u.c + 7*η else 0
  refine ⟨g,err,?_,?_⟩
  · intro j hj
    obtain ⟨s,hs⟩ := hg₁ ⟨j,hj⟩
    unfold err
    rw [dite_eq_left hj]
    exact ⟨s,hs.matches_data (hdim _)⟩
  rw [← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range]
  have hsum : (∑ i : Fin n, width i * err i) =
      (∑ i : Fin n, width i * (4*k*(u i).u.c)) + T*(7*η) := by
    unfold T
    rw [Finset.sum_mul,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold err
    rw [dite_eq_left i.isLt,mul_add]
  rw [hsum]
  linarith only [hcost,hg₂]

variable {d : ℕ} {F : Set (E d)} {e : E d} {f : Frame e} {I : Index d → Set ℝ}
    {H α B cost : ℝ}

/-- The finite mesh with section estimates before the choice of transfer spaces. -/
structure Subdivision (F : Set (E d)) {e : E d} (f : Frame e) (I : Index d → Set ℝ)
    (H α ε q r γ k A B cost : ℝ) (V : Type) [AddCommGroup V] [Module ℝ V] where
  p : ℝ → ℝ
  nonneg : ∀ t, 0 ≤ p t
  integrable : Integrable p
  bound : (∫ t, p t) ≤ B * transverse F e 1
  n : ℕ
  a : ℕ → ℝ
  step : ∀ j < n, a j < a (j+1)
  cover : ∀ i, I i ⊆ Ioc (a 0) (a n)
  ok : ℝ → Prop
  regular : ∀ᵐ t, ok t
  samples : ∀ x : ℕ → ℝ, (∀ i < n, x i ∈ Ioo (a i) (a (i+1)) ∧ ok (x i)) →
    Family V n ε q r γ k A (2*α*H^(d-1)) cost (fun j => a (j+1)-a j)
      (fun j => π*weyl d*vol (sectionAt F f (x j))) (fun j => activeCount I (x j))
      (fun j => activeCount (partialTimes F f H I) (x j)) (fun j => p (x j))

def Subdivision.toMesh (s : Subdivision F f I H α ε q r γ k A B cost V)
    (he : ε ≤ 1/8) (hg : 0 < γ) (hg' : γ ≤ 1/8) : Mesh F f I H α ε q r γ k A B cost V :=
  ⟨s.p,s.nonneg,s.integrable,s.bound,s.n,s.a,s.step,s.cover,s.ok,s.regular,
    fun x hx _ hδ => (s.samples x hx).build he hg hg'
      (fun i hi => sub_pos.mpr (s.step i hi)) hδ⟩

end DrumProof.Grid
