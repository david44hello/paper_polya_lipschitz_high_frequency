-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.Channel
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Phase.Channel
open Module Real Set Filter
open scoped Topology InnerProductSpace

variable {X V : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup V] [Module ℝ V] {A : MetricForm X} {K : LinearMap.BilinForm ℝ X}
    {x y : V →ₗ[ℝ] X} {S T : V → ℝ} {B t δ : ℝ}

/-- On the kernel of the accumulated real conditions, a form on the
current trace minorizes the accumulated action. A positive tolerance
allows the choice of nonsingular elimination parameters. -/
def PhaseBound (A : MetricForm X) (x : V →ₗ[ℝ] X) (S : V → ℝ) (B : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ (n : ℕ) (D : V →ₗ[ℝ] (Fin n → ℝ))
    (K : LinearMap.BilinForm ℝ X) (hk : K.IsSymm),
      π*n + A.phase hk ≤ B + δ ∧ ∀ z, D z = 0 → K (x z) (x z) ≤ S z

theorem PhaseBound.mono (h : PhaseBound A x S B) (hS : ∀ z, S z ≤ T z) {C : ℝ}
    (hb : B ≤ C) : PhaseBound A x T C := by
  intro δ hd
  obtain ⟨n,D,K,hk,hn,hz⟩ := h δ hd
  exact ⟨n,D,K,hk,hn.trans (add_le_add hb le_rfl),fun z h0 => (hz z h0).trans (hS z)⟩

theorem PhaseBound.finish [FiniteDimensional ℝ V] (h : PhaseBound A x S B)
    (hx : ∀ z, x z = 0) (hs : ∀ z, z ≠ 0 → S z < 0) :
    π * finrank ℝ V ≤ B := by
  apply le_of_forall_pos_le_add
  intro δ hd
  obtain ⟨n,D,K,hk,hn,hz⟩ := h δ hd
  have hi : Function.Injective D := by
    apply (injective_iff_map_eq_zero _).mpr
    intro z h₀
    by_contra hne
    have ht := (hz z h₀).trans_lt (hs z hne)
    simp [hx] at ht
  have hl : finrank ℝ V ≤ n := by simpa using LinearMap.finrank_le_finrank_of_injective hi
  linarith only [hn,A.phase_nonneg hk,
    mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hl) pi_pos.le]

theorem step_antitone {s : ℝ} (ht : 0 < t) (h : t ≤ s) (a b : ℝ) :
    stepEnergy s a b ≤ stepEnergy t a b := by
  unfold stepEnergy
  exact sub_le_sub (div_le_div_of_nonneg_left (sq_nonneg _) ht h)
    (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))

omit [FiniteDimensional ℝ X] in
/-- A single forbidden value is harmless because increasing the step
decreases its action, and costs at most the increase in length. -/
theorem avoid_zero (K : LinearMap.BilinForm ℝ X) (v : X) (ht : 0 < t) (hd : 0 < δ) :
    ∃ s, t ≤ s ∧ s ≤ t+δ ∧ pivot K v s ≠ 0 := by
  by_cases hp : pivot K v t = 0
  · refine ⟨t+δ,by linarith,le_rfl,?_⟩
    have hi : (t+δ)⁻¹ ≤ t⁻¹ := inv_anti₀ ht (by linarith)
    unfold pivot cot at hp ⊢
    linarith
  exact ⟨t,le_rfl,by linarith,hp⟩

theorem with_condition {n : ℕ} (D : V →ₗ[ℝ] (Fin n → ℝ)) (l : V →ₗ[ℝ] ℝ) :
    ∃ D' : V →ₗ[ℝ] (Fin (n+1) → ℝ), ∀ z, D' z = 0 → D z = 0 ∧ l z = 0 := by
  have h : finrank ℝ ((Fin n → ℝ) × ℝ) = n+1 := by simp [finrank_prod]
  let e := (finBasisOfFinrankEq ℝ _ h).equivFun
  refine ⟨e.toLinearMap.comp (D.prod l),?_⟩
  intro z hz
  have he : (D z,l z) = 0 := e.injective (by rw [map_zero]; exact hz)
  exact ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩

end DrumProof.Phase.Channel
