-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.TraceExtension
public import DrumProof.Action
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Phase.Channel
open Module Real Set Filter
open scoped Topology InnerProductSpace

variable {V X : Type} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    {A : MetricForm X} {x y : V →ₗ[ℝ] X} {L R S E : V → ℝ} {B c : ℝ}

/-- Only the squared norm of the trace on trials needs to be shared
by the full spaces on opposite sides of a cut. -/
def AtTrace (L S : V → ℝ) (B : ℝ) : Prop :=
  ∀ (Y : Type) [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]
    (A : MetricForm Y) (x : V →ₗ[ℝ] Y), (∀ z, A.form (x z) (x z) = L z) →
      PhaseBound A x S B

theorem PhaseBound.atTrace (h : PhaseBound A x S B)
    (he : ∀ z, A.form (x z) (x z) = L z) : AtTrace L S B := by
  intro Y _ _ _ C y hy
  exact h.change (fun z => (he z).trans (hy z).symm)

theorem start (V : Type) [AddCommGroup V] [Module ℝ V] :
    AtTrace (0 : V → ℝ) 0 0 := by
  let Z := Fin 0 → ℝ
  let A := auxiliaryMetric Z
  have h : PhaseBound A (0 : V →ₗ[ℝ] Z) 0 0 := by
    intro δ hd
    have hk : (0 : LinearMap.BilinForm ℝ Z).IsSymm := ⟨fun _ _ => by simp⟩
    have hz : finrank ℝ Z = 0 := by simp [Z]
    have : IsEmpty (Fin (finrank ℝ Z)) := by rw [hz]; infer_instance
    refine ⟨0,0,0,hk,?_,by simp⟩
    simp [MetricForm.phase,Pencil.phi,hd.le]
  exact h.atTrace (fun _ => by simp)

theorem AtTrace.finish [FiniteDimensional ℝ V] (h : AtTrace 0 S B)
    (hs : ∀ z, z ≠ 0 → S z < 0) : π * finrank ℝ V ≤ B :=
  (h ℝ (auxiliaryMetric ℝ) 0 (fun _ => by simp)).finish (fun _ => rfl) hs

def Passage (L R E : V → ℝ) (c : ℝ) : Prop :=
  ∀ {S : V → ℝ} {B : ℝ}, AtTrace L S B → AtTrace R (S+E) (B+c)

theorem passage_of_step
    (hl : ∀ z, A.form (x z) (x z) = L z) (hr : ∀ z, A.form (y z) (y z) = R z)
    (h : ∀ {S : V → ℝ} {B : ℝ}, PhaseBound A x S B → PhaseBound A y (S+E) (B+c)) :
    Passage L R E c := by
  intro S B hs
  exact (h (hs X A x hl)).atTrace hr

theorem Passage.chain {n : ℕ} (Q : ℕ → V → ℝ) (E : ℕ → V → ℝ) (c : ℕ → ℝ)
    (h : ∀ j < n, Passage (Q j) (Q (j+1)) (E j) (c j)) (h0 : Q 0 = 0) :
    AtTrace (Q n) (∑ j ∈ Finset.range n, E j) (∑ j ∈ Finset.range n, c j) := by
  induction n with
  | zero => simpa [h0] using start V
  | succ n ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    exact h n (by omega) (ih fun j hj => h j (by omega))

end DrumProof.Phase.Channel
