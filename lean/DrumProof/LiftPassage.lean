-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.CoarseEnlarge
public import DrumProof.CoarsePassage
public import DrumProof.SlabEndpoint
public import DrumProof.RepairedCut
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Barrier
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

open Module Phase Phase.Channel Projection ProjectionLoss Grid

variable {H D S K F W : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {V : Type} [AddCommGroup V] [Module ℝ V]
    {p : Compression D H} {q : Compression S H} {T : H →ₗ[ℝ] H}
    {t ζ γ c a : ℝ} {domain nodes : Submodule ℝ S} {L G : S → ℝ} {m n : ℕ}
    {k : Core p q K}

def localAction (C : S →ₗ[ℝ] S) (L : S → ℝ) (M : ℝ) (R : S →ₗ[ℝ] W)
    (h : ℝ) (x y : V →ₗ[ℝ] S) (z : V) :=
  intervalAction (fun u => ‖u‖^2 - ⟪C u,u⟫_ℝ) (fun u => L u + M*‖R u‖^2) h (x z) (y z)

theorem cut_repaired (q : Compression S H) (T : H →ₗ[ℝ] H)
    (U : Submodule ℝ S) [FiniteDimensional ℝ U] (ρ : ℝ) (x : V →ₗ[ℝ] S)
    (hx : ∀ z, x z ∈ U) :
    (fun z => ⟪repaired U (q.cut T) ρ (x.codRestrict U hx z),x.codRestrict U hx z⟫_ℝ) =
      traceFamily T (q.J.comp x) ρ := by
  funext z
  rw [Mask.repaired_pair,q.cut_pair,real_inner_self_eq_norm_sq]
  simp only [traceFamily,cutValue,LinearMap.comp_apply,real_inner_self_eq_norm_sq,q.norm_ext]
  rfl

namespace Lift

variable {ρ M : ℝ} {C : S →ₗ[ℝ] S} {R : S →ₗ[ℝ] W}
    (b : Lift (q.cut T) C domain L M R nodes ρ)

def rate := LinearMap.trace ℝ b.U (b.J.comp (repaired b.U (q.cut T) ρ)) +
  (Matrix.trace (correction b.defect)).re

theorem passage (ht : Cap T) (hc : C.IsSymmetric) (hu : ∀ v, ⟪C v,v⟫_ℝ ≤ 1/2 * ‖v‖^2)
    {h : ℝ} (hh : 0 < h) (x y : V →ₗ[ℝ] S)
    (hx : ∀ z, x z ∈ nodes) (hy : ∀ z, y z ∈ nodes) :
    Passage (traceFamily T (q.J.comp x) ρ) (traceFamily T (q.J.comp y) ρ)
      (localAction C L M R h x y) (h * b.rate) := by
  let hx' := fun z => b.contains (hx z)
  let hy' := fun z => b.contains (hy z)
  rw [← cut_repaired q T b.U ρ x hx',← cut_repaired q T b.U ρ y hy']
  have hp (v) : 0 ≤ ⟪q.cut T v,v⟫_ℝ := by rw [q.cut_pair]; exact ht.positive _
  let P := fun u : b.U => L u + M*‖R u‖^2
  intro S' B hS
  exact coarse_passage _ _ (q.cut_symm ht.symm) hp hc hu b.U b.pos b.J b.inverse
    P b.defect (fun _ => sub_sub _ _ _) hh (x.codRestrict b.U hx') (y.codRestrict b.U hy') hS

end Lift

end DrumProof.Barrier
