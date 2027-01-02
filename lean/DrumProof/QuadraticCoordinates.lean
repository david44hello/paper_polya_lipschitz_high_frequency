-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.PacketWeight
public import DrumProof.Enlargement
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Phase
open Module ProjectionLoss
open scoped InnerProductSpace

variable {H Y : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Quadraticity is required on the form domain alone. -/
def QuadraticOn {E : Type} [AddCommGroup E] [Module ℝ E] (F : E → ℝ) : Prop :=
  ∃ L : LinearMap.BilinForm ℝ E, L.IsSymm ∧ ∀ x, F x = L x x

namespace QuadraticOn
variable {X W : Type} [AddCommGroup X] [Module ℝ X] [AddCommGroup W] [Module ℝ W]
    {F G : X → ℝ}

theorem sub (hf : QuadraticOn F) (hg : QuadraticOn G) : QuadraticOn (fun x => F x - G x) := by
  obtain ⟨L,hl,he⟩ := hf
  obtain ⟨K,hk,he'⟩ := hg
  exact ⟨L-K,⟨fun x y => congrArg₂ (· - ·) (hl.eq x y) (hk.eq x y)⟩,
    fun x => congrArg₂ (· - ·) (he x) (he' x)⟩

theorem mul (hf : QuadraticOn F) (a : ℝ) : QuadraticOn (fun x => a * F x) := by
  obtain ⟨L,hl,he⟩ := hf
  exact ⟨a • L,⟨fun x y => congrArg (a * ·) (hl.eq x y)⟩,fun x => congrArg (a * ·) (he x)⟩

theorem neg (hf : QuadraticOn F) : QuadraticOn (fun x => -F x) := by
  simpa using hf.mul (-1)

theorem pull (hf : QuadraticOn F) (j : W →ₗ[ℝ] X) : QuadraticOn (fun x => F (j x)) := by
  obtain ⟨L,hl,he⟩ := hf
  exact ⟨L.comp j j,⟨fun x y => hl.eq _ _⟩,fun x => he _⟩

theorem operator (T : H →ₗ[ℝ] H) (hs : T.IsSymmetric) : QuadraticOn (fun x => ⟪T x,x⟫_ℝ) :=
  ⟨(innerₗ H).comp T,⟨fun x y => (hs x y).trans (real_inner_comm _ _)⟩,fun _ => rfl⟩

theorem sq_norm (j : X →ₗ[ℝ] H) : QuadraticOn (fun x => ‖j x‖^2) := by
  have h : QuadraticOn (fun x : H => ‖x‖^2) :=
    ⟨innerₗ H,⟨fun x y => real_inner_comm y x⟩,fun _ => (real_inner_self_eq_norm_sq _).symm⟩
  exact h.pull j

theorem pencil [FiniteDimensional ℝ X] (hf : QuadraticOn F) (hg : QuadraticOn G)
    (hp : ∀ x, x ≠ 0 → 0 < G x) :
    Nonempty (Pencil F G (Fin (finrank ℝ X))) := by
  obtain ⟨L,hl,he⟩ := hf
  obtain ⟨K,hk,he'⟩ := hg
  let M : MetricForm X := ⟨K,hk,fun x hx => (hp x hx).trans_eq (he' x)⟩
  have he₁ : F = diag L := funext he
  have he₂ : G = diag M.form := funext he'
  rw [he₁,he₂]
  exact M.exists_pencil hl

end QuadraticOn

theorem inverse_exists (C : Y →ₗ[ℝ] Y) (hs : C.IsSymmetric)
    (hh : ∀ x, ⟪C x,x⟫_ℝ ≤ 1/2 * ‖x‖^2)
    (U : Submodule ℝ Y) [FiniteDimensional ℝ U] :
    ∃ J : U →ₗ[ℝ] U, J.IsSymmetric ∧ ∀ x, J x - compression U C (J x) = x := by
  let K : U →ₗ[ℝ] U := LinearMap.id - compression U C
  have hi : Function.Injective K := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    change v - compression U C v = 0 at hv
    have he := sub_eq_zero.mp hv
    have ht := hh v
    rw [← compression_pair U C v v,← he,real_inner_self_eq_norm_sq] at ht
    change ‖v‖^2 ≤ 1/2 * ‖v‖^2 at ht
    exact norm_eq_zero.mp (by nlinarith)
  let E := LinearEquiv.ofInjectiveOfFinrankEq K hi rfl
  have hinv (x : U) : K (E.symm x) = x := E.apply_symm_apply x
  have hks : K.IsSymmetric := by
    intro x y
    change ⟪x - compression U C x,y⟫_ℝ = ⟪x,y - compression U C y⟫_ℝ
    rw [inner_sub_left,inner_sub_right,compression_symm U hs]
  refine ⟨E.symm.toLinearMap,?_,hinv⟩
  intro x y
  have h := hks (E.symm x) (E.symm y)
  rw [hinv,hinv] at h
  exact h.symm

theorem repaired_positive {B : Y →ₗ[ℝ] Y} (hb : ∀ y, 0 ≤ ⟪B y,y⟫_ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) {U : Submodule ℝ Y} [FiniteDimensional ℝ U] (x : U) (hx : x ≠ 0) :
    0 < ⟪repaired U B ρ x,x⟫_ℝ := by
  change 0 < ⟪U.starProjection (B x) + ρ • (x : Y),(x : Y)⟫_ℝ
  rw [repaired_inner_eq B ρ x.property]
  exact add_pos_of_nonneg_of_pos (hb _) (mul_pos hρ (sq_pos_of_ne_zero
    (norm_ne_zero_iff.mpr (show (x:Y) ≠ 0 by simpa using hx))))

end DrumProof.Phase
