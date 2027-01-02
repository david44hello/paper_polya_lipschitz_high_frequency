-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.Phase
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Phase
open Real Module Set
open scoped Classical

def turn (x : ℝ) := Complex.exp ((2:ℂ) * x * Complex.I)

theorem turn_one {x : ℝ} (hx : 0 ≤ x) :
    turn x = 1 ↔ ∃ m : ℕ, x = m * π := by
  rw [turn,Complex.exp_eq_one_iff_of_im_nonneg (by simpa using hx)]
  constructor
  · rintro ⟨m,h⟩
    have he := congrArg Complex.im h
    simp at he
    exact ⟨m,by linarith⟩
  rintro ⟨m,rfl⟩
  refine ⟨m,?_⟩
  push_cast
  ring

variable {X : Type} [AddCommGroup X] [Module ℂ X]
    {n : ℕ}

/-- The dimension of a solution space described by vanishing of the complementary
coordinates. The chosen coordinates need not be unitary. -/
theorem coordinate_nullity {ι : Type} [DecidableEq ι] (D : X →ₗ[ℂ] X)
    (e : X ≃ₗ[ℂ] (ι → ℂ)) (S : Finset ι)
    (h : ∀ v, D v = 0 ↔ ∀ i, i ∉ S → e v i = 0) :
    finrank ℂ (LinearMap.ker D) = S.card := by
  let R : LinearMap.ker D →ₗ[ℂ] (S → ℂ) := LinearMap.pi fun i =>
    (LinearMap.proj i.val).comp (e.toLinearMap.comp (LinearMap.ker D).subtype)
  have hi : Function.Injective R := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    apply Subtype.ext
    apply e.injective
    change e v.val = e 0
    rw [map_zero]
    funext i
    by_cases hh : i ∈ S
    · exact congrFun hv ⟨i,hh⟩
    exact (h v).mp v.property i hh
  have hs : Function.Surjective R := by
    intro v
    let w : ι → ℂ := fun i => if hi : i ∈ S then v ⟨i,hi⟩ else 0
    have hw : e.symm w ∈ LinearMap.ker D := by
      rw [LinearMap.mem_ker,h]
      intro i hni
      simp [w,hni]
    refine ⟨⟨e.symm w,hw⟩,?_⟩
    funext i
    change e (e.symm w) i.val = _
    simp [w,i.property]
  simpa [Module.finrank_pi] using (LinearEquiv.ofBijective R ⟨hi,hs⟩).finrank_eq

/-- The eigenbasis of the unitary in negative wave coordinates detects exactly the
zero-position paths. This counts an arbitrary multiple crossing without a simplicity condition. -/
theorem solution_nullity (P U Z : X →ₗ[ℂ] X) (e : X ≃ₗ[ℂ] (Fin n → ℂ))
    (hz : Function.Bijective Z) (θ : Fin n → ℝ) (ht : ∀ i, 0 ≤ θ i)
    (hu : ∀ v i, e (U v) i = turn (θ i) * e v i)
    (hp : ∀ v, U (Z v) - Z v = (2 * Complex.I) • P v) :
    finrank ℂ (LinearMap.ker P) =
      (Finset.univ.filter fun i => ∃ m : ℕ, θ i = m * π).card := by
  apply coordinate_nullity P ((LinearEquiv.ofBijective Z hz).trans e)
  intro v
  have he : P v = 0 ↔ U (Z v) = Z v := by
    conv_rhs => rw [← sub_eq_zero,hp,smul_eq_zero]
    simp
  rw [he]
  constructor
  · intro h i hi
    have hn : turn (θ i) ≠ 1 := by simpa [turn_one (ht i)] using hi
    have hd := hu (Z v) i
    rw [h] at hd
    exact (mul_eq_zero.mp (show (turn (θ i)-1)*e (Z v) i = 0 by
      rw [sub_mul,one_mul,← hd,sub_self])).resolve_left (sub_ne_zero.mpr hn)
  intro h
  apply e.injective
  funext i
  rw [hu]
  by_cases hi : turn (θ i) = 1
  · simp [hi]
  have hz' : e (Z v) i = 0 := h i (by simpa [turn_one (ht i)] using hi)
  simp [hz']

theorem sum_crossings {l : ℝ} (θ : Fin n → ℝ → ℝ)
    (S : Finset ℝ) (hs : ∀ x ∈ S, x ∈ Ioo 0 l)
    (hc : ∀ i, crossings (θ i) l ⊆ (S : Set ℝ)) :
    (∑ x ∈ S, (Finset.univ.filter fun i => ∃ m : ℕ, θ i x = m * π).card) =
    ∑ i, (crossings (θ i) l).ncard := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : crossings (θ i) l = ↑(S.filter fun x => ∃ m : ℕ, θ i x = m * π) := by
    ext x
    rw [Finset.mem_coe,Finset.mem_filter]
    exact ⟨fun hx => ⟨hc i hx,hx.2⟩,fun hh => ⟨hs x hh.1,hh.2⟩⟩
  rw [he,Set.ncard_coe_finset,Finset.card_filter]

end DrumProof.Phase
