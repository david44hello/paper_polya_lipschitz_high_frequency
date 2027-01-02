-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.PencilTrace
public import DrumProof.QuadraticCoordinates
public import DrumProof.PositiveMass
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Phase.Channel
open Module Real Set Filter
open scoped Topology InnerProductSpace

variable {X V ι : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup V] [Module ℝ V] [Fintype ι] (A : MetricForm X)

omit [FiniteDimensional ℝ X] in
theorem metric_quadratic (T : X →ₗ[ℝ] X) :
    QuadraticOn (fun x => A.form (T x) x) := by
  let L : LinearMap.BilinForm ℝ X := LinearMap.comp A.form T
  let K := (1/2:ℝ) • (L + LinearMap.flip L)
  have he (x y) : K x y = 1/2 * (A.form (T x) y + A.form (T y) x) := rfl
  refine ⟨K,⟨fun x y => ?_⟩,fun x => ?_⟩
  · rw [he,he,add_comm]
  rw [he]
  ring

/-- The positive part of the defect gives a rate operator dominating
both the physical potential and the dual kinetic form. No simultaneous
diagonalization of those two forms is assumed. -/
theorem corrected_passage (T : X →ₗ[ℝ] X) {K P D : X → ℝ}
    (p : Pencil D (diag A.form) ι)
    (hd : ∀ x, D x = A.form (T x) x - P x)
    (ht : ∀ x, x ≠ 0 → 0 < A.form (T x) x)
    (hk : ∀ x y, 2*A.form x y ≤ K x + A.form (T y) y)
    {h : ℝ} (hh : 0 < h) (x y : V →ₗ[ℝ] X) :
    Passage (fun z => A.form (x z) (x z)) (fun z => A.form (y z) (y z))
      (fun z => intervalAction K P h (x z) (y z))
      (h * (LinearMap.trace ℝ X T + ∑ i, max (-p.eig i) 0)) := by
  obtain ⟨U,hU,htr⟩ := diagonal_map A p (fun i => max (-p.eig i) 0)
  let Q := fun v => A.form ((T+U) v) v
  have he (v) : Q v = A.form (T v) v + ∑ i, max (-p.eig i) 0 * (p.coords v i)^2 := by
    dsimp only [Q,LinearMap.add_apply]
    rw [map_add,LinearMap.add_apply,hU]
  have hq (v) : A.form (T v) v ≤ Q v := by
    rw [he]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
      mul_nonneg (le_max_right _ _) (sq_nonneg _))
  have hP (v) : P v ≤ Q v := by
    have hm := p.majorize v
    rw [hd] at hm
    rw [he]
    linarith only [hm]
  have ha : QuadraticOn (diag A.form) := ⟨A.form,A.symm,fun _ => rfl⟩
  obtain ⟨q⟩ := (metric_quadratic A (T+U)).pencil ha A.pos
  have hcost : (∑ i, q.eig i) = LinearMap.trace ℝ X T + ∑ i, max (-p.eig i) 0 := by
    rw [trace_of_pencil A q (T+U) (fun _ => rfl),map_add,htr]
  rw [← hcost]
  intro S B hs
  exact affine_passage A q hh (fun v hv => (ht v hv).trans_le (hq v))
    (fun u v => (hk u v).trans (add_le_add le_rfl (hq v))) hP x y hs

end DrumProof.Phase.Channel
