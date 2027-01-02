-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.ChannelCountBound
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Phase.Channel
open Module Real Set Filter
open scoped Topology InnerProductSpace

variable {X V ι : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup V] [Module ℝ V] [Fintype ι] {Q K P : X → ℝ}
    (A : MetricForm X) (p : Pencil Q (diag A.form) ι)

omit [FiniteDimensional ℝ X] in
theorem metric_coords (x y : X) : A.form x y = ∑ i, p.coords x i * p.coords y i := by
  have h := polarize A.symm p.coords (fun _ => 1) (by
    intro z; simpa only [one_mul,diag] using p.metric z) x y
  simpa only [one_mul] using h

omit [FiniteDimensional ℝ X] in
theorem positive_rates (hq : ∀ x, x ≠ 0 → 0 < Q x) (i : ι) : 0 < p.eig i := by
  classical
  let v := p.coords.symm (Pi.single i 1)
  have hv : v ≠ 0 := by
    intro h
    have h₁ : p.coords v i = 1 := by simp [v]
    simp [h] at h₁
  have hh := hq v hv
  rw [p.energy] at hh
  simpa [v,Pi.single_apply] using hh

omit [FiniteDimensional ℝ X] in
/-- Complete the square in the majorizing potential, in coordinates
where the boundary metric is Euclidean. -/
theorem inverse_form (hp : ∀ i, 0 < p.eig i)
    (hk : ∀ x y, 2 * A.form x y ≤ K x + Q y) (x : X) :
    (∑ i, (p.coords x i)^2 / p.eig i) ≤ K x := by
  let y := p.coords.symm fun i => p.coords x i / p.eig i
  have h := hk x y
  rw [metric_coords A p,p.energy] at h
  apply le_trans _ (sub_le_iff_le_add.mpr h)
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [y,LinearEquiv.apply_symm_apply]
  have hi := hp i
  apply le_of_eq
  field_simp
  ring

/-- Exact integral of the constant kinetic and potential forms on a
line between the endpoints, when the two forms are quadratic. -/
def intervalAction (K P : X → ℝ) (h : ℝ) (x y : X) :=
  K (y-x) / h - h/6 * (P x + P y + P (x+y))

omit [FiniteDimensional ℝ X] in
theorem compare_action {h : ℝ} (hh : 0 < h) (hp : ∀ i, 0 < p.eig i)
    (hk : ∀ x y, 2 * A.form x y ≤ K x + Q y) (hP : ∀ x, P x ≤ Q x) (x y : X) :
    (∑ i, affineEnergy (h*p.eig i) (p.coords x i) (p.coords y i)) ≤
      intervalAction K P h x y := by
  have hm := div_le_div_of_nonneg_right (inverse_form A p hp hk (y-x)) hh.le
  have hn := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (hP x) (hP y)) (hP (x+y)))
    (show 0 ≤ h/6 by positivity)
  refine le_trans (le_of_eq ?_) (sub_le_sub hm hn)
  rw [p.energy,p.energy,p.energy,← Finset.sum_add_distrib,← Finset.sum_add_distrib,
    Finset.mul_sum,Finset.sum_div,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [affineEnergy,map_sub,map_add,Pi.sub_apply,Pi.add_apply]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

/-- Finite transfer on an affine interval. It suffices to bound the
potential by Q and the dual kinetic form by Q in the same metric. -/
theorem affine_passage {h : ℝ} (hh : 0 < h)
    (hq : ∀ x, x ≠ 0 → 0 < Q x) (hk : ∀ x y, 2 * A.form x y ≤ K x + Q y)
    (hP : ∀ x, P x ≤ Q x) (x y : V →ₗ[ℝ] X) :
    Passage (fun z => A.form (x z) (x z)) (fun z => A.form (y z) (y z))
      (fun z => intervalAction K P h (x z) (y z)) (h * ∑ i, p.eig i) := by
  classical
  let v (i : ι) := p.coords.symm (Pi.single i 1)
  have hv (i) (z : X) : A.form (v i) z = p.coords z i := by
    rw [metric_coords A p]
    simp [v,Pi.single_apply]
  have hd (i) : A.form (v i) (v i) = 1 := by rw [hv]; simp [v]
  have ho (i j) (hij : i ≠ j) : A.form (v i) (v j) = 0 := by
    rw [hv]
    simp [v,hij]
  have he (z) : y z = x z + ∑ i, (A.form (v i) (y z) - A.form (v i) (x z)) • v i := by
    apply p.coords.injective
    ext i
    simp [hv,v,map_sum,Finset.sum_apply,Pi.single_apply]
  have hp := positive_rates A p hq
  apply passage_of_step (A := A) (x := x) (y := y) (fun _ => rfl) (fun _ => rfl)
  intro S B hs
  have hm := hs.channels v hd ho (fun i => h*p.eig i) (fun i => mul_pos hh (hp i)) he
  apply hm.mono
  · intro z
    simp only [hv,Pi.add_apply]
    exact add_le_add le_rfl (compare_action A p hh hp hk hP _ _)
  rw [Finset.mul_sum]

end DrumProof.Phase.Channel
