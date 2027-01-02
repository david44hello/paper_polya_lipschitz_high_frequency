-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.Wave
public import DrumProof.Junction
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Phase
open Real Matrix Set Module CayleyGraph
open Complex (I)
open scoped Classical

theorem cayley_angle (x : ℝ) :
    turn (angle x) * ((x:ℂ)-I) = (x:ℂ)+I := by
  let a := angle x
  have hc : Complex.cos a = (x:ℂ) * Complex.sin a := by
    rw [← Complex.ofReal_cos,← Complex.ofReal_sin,← Complex.ofReal_mul]
    congr 1
    unfold a angle
    rw [cos_pi_div_two_sub,sin_pi_div_two_sub,sin_arctan,cos_arctan]
    ring
  have he : Complex.exp (a*I) * ((x:ℂ)-I) = Complex.exp (-(a:ℂ)*I) * ((x:ℂ)+I) := by
    rw [Complex.exp_mul_I,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg,hc]
    ring
  change Complex.exp (2*(a:ℂ)*I) * _ = _
  rw [show 2*(a:ℂ)*I = a*I+a*I by ring,Complex.exp_add,mul_assoc,he,← mul_assoc,
    ← Complex.exp_add,neg_mul,add_neg_cancel,Complex.exp_zero,one_mul]

theorem turn_remainder (x : ℝ) : turn (remainderAngle x) = turn x := by
  unfold turn remainderAngle
  push_cast
  rw [show (2:ℂ)*(x-↑⌊x / π⌋₊*π)*I = 2*x*I - ↑⌊x / π⌋₊*(2*π*I) by ring,
    Complex.exp_sub,Complex.exp_nat_mul_two_pi_mul_I,div_one]

private theorem turn_eq_ordered {x y : ℝ} (hx : x ∈ Ico 0 π) (hy : y ∈ Ico 0 π)
    (hle : y ≤ x) (he : turn x = turn y) : x = y := by
  have h : turn (x-y) = 1 := by
    unfold turn at *
    rw [Complex.ofReal_sub,mul_sub,sub_mul,Complex.exp_sub,he,div_self (Complex.exp_ne_zero _)]
  obtain ⟨m,hm⟩ := (turn_one (sub_nonneg.mpr hle)).mp h
  by_cases hn : m = 0
  · simpa [hn,sub_eq_zero] using hm
  have h₁ : (1:ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  linarith [le_mul_of_one_le_left pi_pos.le h₁,hx.2,hy.1]

theorem turn_injective : InjOn turn (Ico 0 π) := by
  intro x hx y hy he
  rcases le_total y x with h|h
  · exact turn_eq_ordered hx hy h he
  exact (turn_eq_ordered hy hx h he.symm).symm

variable {n : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]

private theorem fiber_nullity (U : Vec n →ₗ[ℂ] Vec n) (e : Vec n ≃ₗ[ℂ] (ι → ℂ))
    (u : ι → ℝ) (hu : ∀ i, u i ∈ Ico 0 π)
    (he : ∀ v i, e (U v) i = turn (u i) * e v i) {a : ℝ} (ha : a ∈ Ico 0 π) :
    finrank ℂ (LinearMap.ker (U - turn a • LinearMap.id)) =
      (Finset.univ.filter (fun i => u i = a)).card := by
  apply coordinate_nullity _ e
  intro v
  rw [LinearMap.sub_apply,sub_eq_zero,LinearMap.smul_apply,LinearMap.id_apply]
  constructor
  · intro h i hi
    have h₁ := he v i
    rw [h,map_smul,Pi.smul_apply,smul_eq_mul] at h₁
    apply (mul_eq_zero.mp (show (turn (u i) - turn a) * e v i = 0 by
      rw [sub_mul,h₁,sub_self])).resolve_left
    exact sub_ne_zero.mpr fun h => hi (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,turn_injective (hu i) ha h⟩)
  intro h
  apply e.injective
  funext i
  rw [he,map_smul,Pi.smul_apply,smul_eq_mul]
  by_cases hi : u i = a
  · rw [hi]
  rw [h i (by simp [hi]),mul_zero,mul_zero]

/-- Uniqueness of total half-phase for different diagonalizations, including ties. -/
theorem phase_invariant (U : Vec n →ₗ[ℂ] Vec n)
    (e : Vec n ≃ₗ[ℂ] (ι → ℂ)) (f : Vec n ≃ₗ[ℂ] (κ → ℂ)) (u : ι → ℝ) (v : κ → ℝ)
    (hu : ∀ i, u i ∈ Ico 0 π) (hv : ∀ i, v i ∈ Ico 0 π)
    (he : ∀ w i, e (U w) i = turn (u i) * e w i)
    (hf : ∀ w i, f (U w) i = turn (v i) * f w i) :
    (∑ i, u i) = ∑ i, v i := by
  let s := Finset.univ.image u ∪ Finset.univ.image v
  have h₁ (i) (hi : i ∈ Finset.univ) : u i ∈ s := Finset.mem_union_left _ (Finset.mem_image_of_mem u hi)
  have h₂ (i) (hi : i ∈ Finset.univ) : v i ∈ s := Finset.mem_union_right _ (Finset.mem_image_of_mem v hi)
  refine (Finset.sum_fiberwise_of_maps_to' h₁ (fun x => x)).symm.trans
    (Eq.trans ?_ (Finset.sum_fiberwise_of_maps_to' h₂ (fun x => x)))
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha' : a ∈ Ico 0 π := by
    rcases Finset.mem_union.mp ha with h | h
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact hu i
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact hv i
  rw [Finset.sum_const,Finset.sum_const,← fiber_nullity U e u hu he ha',
    ← fiber_nullity U f v hv hf ha']

end DrumProof.Phase
