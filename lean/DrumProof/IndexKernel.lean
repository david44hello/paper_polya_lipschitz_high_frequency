-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.QuadraticCoordinates
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Barrier
open Module

set_option autoImplicit false

/-- A bound on the positive index gives linear constraints whose common
kernel is nonpositive, even when the ambient space is infinite dimensional. -/
theorem kernel_of_index {X : Type} [AddCommGroup X] [Module ℝ X] {A : X → ℝ} {n : ℕ}
    (hq : Phase.QuadraticOn A)
    (hi : ∀ U : Submodule ℝ X, FiniteDimensional ℝ U →
      (∀ x ∈ U, x ≠ 0 → 0 < A x) → finrank ℝ U ≤ n) :
    ∃ L : X →ₗ[ℝ] (Fin n → ℝ), ∀ x, L x = 0 → A x ≤ 0 := by
  obtain ⟨B,hs,ha⟩ := hq
  let S : Set ℕ := {k | ∃ U : Submodule ℝ X, FiniteDimensional ℝ U ∧
    (∀ x ∈ U, x ≠ 0 → 0 < A x) ∧ finrank ℝ U = k}
  have hn : S.Nonempty := ⟨_,⊥,inferInstance,by simp,rfl⟩
  have hb : BddAbove S := by
    refine ⟨n,?_⟩
    rintro _ ⟨U,hf,hu,rfl⟩
    exact hi U hf hu
  obtain ⟨U,hf,hu,hd⟩ := Nat.sSup_mem hn hb
  let b := finBasis ℝ U
  let v (i : Fin n) : U := if h : i.val < finrank ℝ U then b ⟨i.val,h⟩ else 0
  let L : X →ₗ[ℝ] (Fin n → ℝ) := LinearMap.pi fun i => B (v i : X)
  refine ⟨L,?_⟩
  intro x hx
  have hzero : (B x).comp U.subtype = 0 := by
    apply b.ext
    intro i
    let j := Fin.castLE (hi U hf hu) i
    have hv : v j = b i := dite_eq_left i.isLt
    have he : B (v j : X) x = 0 := congrFun hx j
    change B x (b i : X) = 0
    rw [hs.eq,← hv,he]
  have ho (y : X) (hy : y ∈ U) : B x y = 0 := LinearMap.congr_fun hzero ⟨y,hy⟩
  by_contra! hp
  rw [ha] at hp
  have hlt : U < U ⊔ Submodule.span ℝ {x} := by
    refine lt_of_le_not_ge le_sup_left fun h => ?_
    exact hp.ne' (ho x (h (Submodule.mem_sup_right (Submodule.mem_span_singleton_self x))))
  apply (Submodule.finrank_lt_finrank_of_lt hlt).not_ge
  rw [hd]
  refine le_csSup hb ⟨_,inferInstance,?_,rfl⟩
  intro w hw hne
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hw
  obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hz
  have hyx : B y x = 0 := (hs.eq y x).trans (ho y hy)
  have he : A (y + r • x) = A y + r^2 * B x x := by
    simp only [ha,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
      smul_eq_mul,ho y hy,hyx]
    ring
  rw [he]
  by_cases hy' : y = 0
  · subst y
    have hr : r ≠ 0 := by rintro rfl; simp at hne
    simpa [ha] using mul_pos (sq_pos_of_ne_zero hr) hp
  exact add_pos_of_pos_of_nonneg (hu y hy hy') (mul_nonneg (sq_nonneg _) hp.le)

end DrumProof.Barrier
