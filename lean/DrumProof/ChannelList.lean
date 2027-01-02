-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.ChannelAffine
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Phase.Channel
open Module Real Set Filter
open scoped Topology InnerProductSpace

variable {X V ι : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup V] [Module ℝ V] {A : MetricForm X} {x y : V →ₗ[ℝ] X}
    {S : V → ℝ} {B : ℝ}

private def partialMove (x : V →ₗ[ℝ] X) (v : ι → X) (r : ι → V →ₗ[ℝ] ℝ) (s : Finset ι) :=
  x + ∑ i ∈ s, (r i).smulRight (v i)

omit [FiniteDimensional ℝ X] in
private theorem partial_eval (x : V →ₗ[ℝ] X) (v : ι → X) (r : ι → V →ₗ[ℝ] ℝ)
    (s : Finset ι) (z : V) :
    partialMove x v r s z = x z + ∑ i ∈ s, r i z • v i := by
  simp [partialMove,LinearMap.sum_apply]

/-- Independent scalar affine actions may be processed one coordinate
at a time, with the boundary form coupled across all coordinates. -/
theorem PhaseBound.channels [Fintype ι] (h : PhaseBound A x S B) (v : ι → X)
    (hv : ∀ i, A.form (v i) (v i) = 1) (ho : ∀ i j, i ≠ j → A.form (v i) (v j) = 0)
    (t : ι → ℝ) (ht : ∀ i, 0 < t i)
    (he : ∀ z, y z = x z + ∑ i, (A.form (v i) (y z) - A.form (v i) (x z)) • v i) :
    PhaseBound A y (fun z => S z + ∑ i, affineEnergy (t i) (A.form (v i) (x z)) (A.form (v i) (y z)))
      (B + ∑ i, t i) := by
  classical
  let r := fun i => (A.form (v i)).comp y - (A.form (v i)).comp x
  let P := partialMove x v r
  let E := fun i z => affineEnergy (t i) (A.form (v i) (x z)) (A.form (v i) (y z))
  have hmove (s : Finset ι) (i : ι) (hi : i ∉ s) (z : V) :
      P (insert i s) z = P s z + r i z • v i := by
    unfold P
    rw [partial_eval,partial_eval,Finset.sum_insert hi]
    abel
  have hx (s : Finset ι) (i : ι) (hi : i ∉ s) (z : V) :
      A.form (v i) (P s z) = A.form (v i) (x z) := by
    unfold P
    rw [partial_eval,map_add,map_sum,Finset.sum_eq_zero,add_zero]
    intro j hj
    rw [map_smul,ho i j (by rintro rfl; contradiction),smul_zero]
  have hp (s : Finset ι) :
      PhaseBound A (P s) (fun z => S z + ∑ i ∈ s, E i z) (B + ∑ i ∈ s, t i) := by
    induction s using Finset.induction_on with
    | empty => simpa [P,partialMove] using h
    | @insert i s hi ih =>
      have hback (z : V) : P s z = P (insert i s) z + (-r i) z • v i := by
        rw [hmove s i hi,LinearMap.neg_apply,neg_smul,add_neg_cancel_right]
      have hy (z : V) : A.form (v i) (P (insert i s) z) = A.form (v i) (y z) := by
        rw [hmove s i hi,map_add,hx s i hi,map_smul,hv,smul_eq_mul,mul_one]
        change A.form (v i) (x z) + (A.form (v i) (y z) - A.form (v i) (x z)) = _
        abel
      have hk := ih.affine (v i) (hv i) (ht i) (-r i) hback
      simp only [Finset.sum_insert hi,hx s i hi,hy,E] at hk ⊢
      simpa only [add_assoc,add_comm,add_left_comm] using hk
  have hz : P Finset.univ = y := by
    ext z
    exact (partial_eval x v r _ z).trans (he z).symm
  have hh := hp Finset.univ
  rw [hz] at hh
  exact hh

end DrumProof.Phase.Channel
