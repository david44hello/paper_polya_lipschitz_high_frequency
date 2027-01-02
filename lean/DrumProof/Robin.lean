-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.Endpoint
public import DrumProof.IntervalTransfer
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Phase
open Real Matrix Set Module CayleyGraph
open Complex (I)
open scoped Matrix.Norms.Operator InnerProductSpace ComplexOrder

variable {V : Type} [AddCommGroup V] [Module ℝ V] {n : ℕ} {P X : Mat n}
    {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The normalized Robin equations in an eigenbasis on the opening. The orthogonal
complement imposes only a vanishing position. -/
structure Robin (P X : Mat n) (eig : ι → ℝ) (κ : Type) where
  basis : Vec n ≃ₗ[ℂ] ((ι ⊕ κ) → ℂ)
  momentum : ∀ v i, basis (P *ᵥ v) (.inl i) = (eig i:ℂ) * basis (X *ᵥ v) (.inl i)
  dirichlet : ∀ v i, basis (X *ᵥ v) (.inr i) = 0

def endpointAngles (eig : ι → ℝ) (κ : Type) : (ι ⊕ κ) → ℝ :=
  Sum.elim (fun i => angle (eig i)) (fun _ => 0)

omit [Fintype ι] [Fintype κ] in
theorem Robin.diagonal {eig : ι → ℝ} (r : Robin P X eig κ) (h : Frame P X)
    (w : Vec n) (i : ι ⊕ κ) :
    r.basis (cayleyU P X *ᵥ w) i = turn (endpointAngles eig κ i) * r.basis w i := by
  obtain ⟨v,rfl⟩ := (mulVec_surjective_iff_isUnit.mpr (isUnit_zMinus h.wronskian h.independent)) w
  rw [mulVec_mulVec,(cayleyU_spec h.wronskian h.independent).2.2,zPlus,zMinus,
    add_mulVec,sub_mulVec,smul_mulVec,map_add,map_sub,map_smul,Pi.add_apply,Pi.sub_apply,
    Pi.smul_apply,smul_eq_mul]
  cases i with
  | inl i =>
    rw [r.momentum]
    change _ = turn (angle (eig i)) * _
    rw [← sub_mul,← add_mul,← mul_assoc,cayley_angle]
  | inr i => simp [r.dirichlet,endpointAngles,turn]

/-- No ordering compatibility between the branches and the boundary eigenvalues is required. -/
theorem Robin.phase {eig : ι → ℝ} (r : Robin P X eig κ) (h : Frame P X)
    (θ : Fin n → ℝ) (ht : ∀ i, θ i ∈ Ico 0 π)
    (e : Vec n ≃ₗ[ℂ] Vec n)
    (he : ∀ w i, e (cayleyU P X *ᵥ w) i = turn (θ i) * e w i) :
    (∑ i, θ i) = ∑ i, angle (eig i) := by
  have ha : ∀ i, endpointAngles eig κ i ∈ Ico 0 π := by
    rintro (i|i)
    · exact ⟨(angle_bounds (eig i)).1.le,(angle_bounds (eig i)).2⟩
    exact ⟨le_rfl,pi_pos⟩
  have heq := phase_invariant (cayleyU P X).mulVecLin e r.basis θ _ ht ha he (r.diagonal h)
  simpa [Fintype.sum_sum_type,endpointAngles] using heq

/-- A pointwise labeling at an endpoint. -/
def Labels (P X : Mat n) (θ : Fin n → ℝ) : Prop :=
  ∃ e : Vec n ≃ₗ[ℂ] Vec n, ∀ w i, e (cayleyU P X *ᵥ w) i = turn (θ i) * e w i

theorem initial_phase (b : Boundary V)
    (r : Robin P X (b.metric.pencil b.symm).eig κ) (h : Frame P X)
    (θ : Fin n → ℝ → ℝ) (ht : ∀ i, θ i 0 ∈ Ico 0 π)
    (he : Labels P X (fun i => θ i 0)) : total θ 0 = b.phase := by
  obtain ⟨e,he⟩ := he
  exact r.phase h _ ht e he

theorem final_phase (b : Boundary V)
    (r : Robin P X (b.metric.pencil b.symm).eig κ) (h : Frame P X)
    (θ : Fin n → ℝ → ℝ) (l : ℝ) (ht : ∀ i, 0 ≤ θ i l)
    (he : Labels P X (fun i => θ i l)) :
    (∑ i, remainderAngle (θ i l)) = b.phase := by
  obtain ⟨e,he⟩ := he
  refine r.phase h (fun i => remainderAngle (θ i l)) (fun i => remainder_bounds (ht i)) e ?_
  intro w i
  rw [turn_remainder,he]

end DrumProof.Phase
