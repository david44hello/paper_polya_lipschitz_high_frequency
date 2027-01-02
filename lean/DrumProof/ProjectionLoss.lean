-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Tactic

@[expose] public noncomputable section

namespace DrumProof.ProjectionLoss

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def repaired (X : Submodule ℝ H) [X.HasOrthogonalProjection]
    (B : Module.End ℝ H) (ρ : ℝ) : Module.End ℝ X :=
  X.orthogonalProjectionOnto.toLinearMap.comp (B.comp X.subtype) +
    ρ • (LinearMap.id : Module.End ℝ X)

variable {B : Module.End ℝ H} {ρ s : ℝ}

section Projection

variable {X : Submodule ℝ H} [X.HasOrthogonalProjection]

@[simp]
theorem coe_repaired_apply (x : X) :
    (repaired X B ρ x : H) =
      X.starProjection (B (x : H)) + ρ • (x : H) :=
  rfl

theorem repaired_inner_eq (B : Module.End ℝ H) (ρ : ℝ)
    {x : H} (hx : x ∈ X) :
    ⟪X.starProjection (B x) + ρ • x, x⟫_ℝ =
      ⟪B x, x⟫_ℝ + ρ * ‖x‖ ^ 2 := by
  rw [inner_add_left, X.inner_starProjection_left_eq_right,
    X.starProjection_eq_self_iff.mpr hx, real_inner_smul_left,
    real_inner_self_eq_norm_sq]

theorem inner_le_repaired (B : Module.End ℝ H) (hρ : 0 ≤ ρ)
    {x : H} (hx : x ∈ X) :
    ⟪B x, x⟫_ℝ ≤ ⟪X.starProjection (B x) + ρ • x, x⟫_ℝ := by
  rw [repaired_inner_eq B ρ hx]
  exact le_add_of_nonneg_right (mul_nonneg hρ (sq_nonneg _))

theorem repaired_norm_sq_eq (B : Module.End ℝ H) (hρ : 0 ≤ ρ)
    {x : H} (hx : x ∈ X) :
    ‖X.starProjection (B x) + ρ • x‖ ^ 2 =
      ‖X.starProjection (B x)‖ ^ 2 +
        2 * (ρ * ⟪B x, x⟫_ℝ) + (ρ * ‖x‖) ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_right,
    X.inner_starProjection_left_eq_right, X.starProjection_eq_self_iff.mpr hx,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg hρ]

theorem norm_sq_le_repaired_of_loss
    {x : H} (hx : x ∈ X)
    (hB : 0 ≤ ⟪B x, x⟫_ℝ) (hρ : 0 ≤ ρ)
    (hloss : ‖B x - X.starProjection (B x)‖ ≤ ρ * ‖x‖) :
    ‖B x‖ ^ 2 ≤ ‖X.starProjection (B x) + ρ • x‖ ^ 2 := by
  rw [Submodule.norm_sq_eq_add_norm_sq_starProjection (B x) X,
    Submodule.starProjection_orthogonal_val, repaired_norm_sq_eq B hρ hx]
  refine add_le_add (le_add_of_nonneg_right ?_) ?_
  · exact mul_nonneg (by norm_num) (mul_nonneg hρ hB)
  · exact pow_le_pow_left₀ (norm_nonneg _) hloss 2

theorem norm_sq_le_repaired
    (hB : ∀ x : H, 0 ≤ ⟪B x, x⟫_ℝ) (hρ : 0 ≤ ρ)
    (hloss : ∀ x ∈ X, ‖B x - X.starProjection (B x)‖ ≤ ρ * ‖x‖)
    {x : H} (hx : x ∈ X) :
    ‖B x‖ ^ 2 ≤ ‖X.starProjection (B x) + ρ • x‖ ^ 2 :=
  norm_sq_le_repaired_of_loss hx (hB x) hρ (hloss x hx)

theorem projection_repair
    (hB : ∀ x : H, 0 ≤ ⟪B x, x⟫_ℝ) (hρ : 0 ≤ ρ)
    (hloss : ∀ x ∈ X, ‖B x - X.starProjection (B x)‖ ≤ ρ * ‖x‖)
    {x : H} (hx : x ∈ X) :
    ‖B x‖ ^ 2 ≤ ‖X.starProjection (B x) + ρ • x‖ ^ 2 ∧
      ⟪B x, x⟫_ℝ ≤ ⟪X.starProjection (B x) + ρ • x, x⟫_ℝ :=
  ⟨norm_sq_le_repaired hB hρ hloss hx, inner_le_repaired B hρ hx⟩

theorem repaired_form_le (L : H → ℝ)
    (hB : ∀ x : H, 0 ≤ ⟪B x, x⟫_ℝ) (hρ : 0 ≤ ρ)
    (hloss : ∀ x ∈ X, ‖B x - X.starProjection (B x)‖ ≤ ρ * ‖x‖)
    (hs : 0 ≤ s) {x : H} (hx : x ∈ X) :
    L x - ‖X.starProjection (B x) + ρ • x‖ ^ 2 -
        s * ⟪X.starProjection (B x) + ρ • x, x⟫_ℝ ≤
      L x - ‖B x‖ ^ 2 - s * ⟪B x, x⟫_ℝ := by
  obtain ⟨hnorm, hinner⟩ := projection_repair hB hρ hloss hx
  exact sub_le_sub (sub_le_sub le_rfl hnorm)
    (mul_le_mul_of_nonneg_left hinner hs)

theorem positive_subspace_of_repair (L : H → ℝ)
    {Y : Submodule ℝ H} (hYX : Y ≤ X)
    (hB : ∀ x : H, 0 ≤ ⟪B x, x⟫_ℝ) (hρ : 0 ≤ ρ)
    (hloss : ∀ x ∈ X, ‖B x - X.starProjection (B x)‖ ≤ ρ * ‖x‖)
    (hs : 0 ≤ s)
    (hpos : ∀ x ∈ Y, x ≠ 0 →
      0 < L x - ‖X.starProjection (B x) + ρ • x‖ ^ 2 -
        s * ⟪X.starProjection (B x) + ρ • x, x⟫_ℝ) :
    ∀ x ∈ Y, x ≠ 0 →
      0 < L x - ‖B x‖ ^ 2 - s * ⟪B x, x⟫_ℝ := by
  intro x hx hx0
  exact lt_of_lt_of_le (hpos x hx hx0)
    (repaired_form_le L hB hρ hloss hs (hYX hx))

theorem positive_map_of_repair (L : H → ℝ)
    (Y : Submodule ℝ X)
    (hB : ∀ x : H, 0 ≤ ⟪B x, x⟫_ℝ) (hρ : 0 ≤ ρ)
    (hloss : ∀ x ∈ X, ‖B x - X.starProjection (B x)‖ ≤ ρ * ‖x‖)
    (hs : 0 ≤ s)
    (hpos : ∀ x ∈ Y, x ≠ 0 →
      0 < L (x : H) - ‖repaired X B ρ x‖ ^ 2 -
        s * ⟪repaired X B ρ x, x⟫_ℝ) :
    ∀ x ∈ Y.map X.subtype, x ≠ 0 →
      0 < L x - ‖B x‖ ^ 2 - s * ⟪B x, x⟫_ℝ := by
  rintro y ⟨x, hx, rfl⟩ hy
  have hx0 : x ≠ 0 := by
    intro he
    subst x
    exact hy rfl
  refine lt_of_lt_of_le ?_ (repaired_form_le L hB hρ hloss hs x.property)
  exact hpos x hx hx0

end Projection

theorem inner_sub_sq_sub_smul_eq (L : Module.End ℝ H)
    (hBsymm : B.IsSymmetric) (s : ℝ) (x : H) :
    ⟪(L - B ^ 2 - s • B) x, x⟫_ℝ =
      ⟪L x, x⟫_ℝ - ‖B x‖ ^ 2 - s * ⟪B x, x⟫_ℝ := by
  rw [pow_two]
  change ⟪L x - B (B x) - s • B x, x⟫_ℝ =
    ⟪L x, x⟫_ℝ - ‖B x‖ ^ 2 - s * ⟪B x, x⟫_ℝ
  rw [inner_sub_left, inner_sub_left, hBsymm (B x) x,
    real_inner_self_eq_norm_sq, real_inner_smul_left]

theorem positive_operator_subspace_of_repair
    {X : Submodule ℝ H} [X.HasOrthogonalProjection]
    (L : Module.End ℝ H) {Y : Submodule ℝ H} (hYX : Y ≤ X)
    (hBsymm : B.IsSymmetric)
    (hB : ∀ x : H, 0 ≤ ⟪B x, x⟫_ℝ) (hρ : 0 ≤ ρ)
    (hloss : ∀ x ∈ X, ‖B x - X.starProjection (B x)‖ ≤ ρ * ‖x‖)
    (hs : 0 ≤ s)
    (hpos : ∀ x ∈ Y, x ≠ 0 →
      0 < ⟪L x, x⟫_ℝ - ‖X.starProjection (B x) + ρ • x‖ ^ 2 -
        s * ⟪X.starProjection (B x) + ρ • x, x⟫_ℝ) :
    ∀ x ∈ Y, x ≠ 0 → 0 < ⟪(L - B ^ 2 - s • B) x, x⟫_ℝ := by
  intro x hx hx0
  rw [inner_sub_sq_sub_smul_eq L hBsymm s x]
  exact positive_subspace_of_repair (fun z => ⟪L z, z⟫_ℝ)
    hYX hB hρ hloss hs hpos x hx hx0

theorem positive_operator_map_of_repair
    {X : Submodule ℝ H} [FiniteDimensional ℝ X]
    (L : Module.End ℝ H) (Y : Submodule ℝ X)
    (hBsymm : B.IsSymmetric)
    (hB : ∀ x : H, 0 ≤ ⟪B x, x⟫_ℝ) (hρ : 0 ≤ ρ)
    (hloss : ∀ x ∈ X, ‖B x - X.starProjection (B x)‖ ≤ ρ * ‖x‖)
    (hs : 0 ≤ s)
    (hpos : ∀ x ∈ Y, x ≠ 0 →
      0 < ⟪L (x : H), (x : H)⟫_ℝ - ‖repaired X B ρ x‖ ^ 2 -
        s * ⟪repaired X B ρ x, x⟫_ℝ) :
    ∀ x ∈ Y.map X.subtype, x ≠ 0 →
      0 < ⟪(L - B ^ 2 - s • B) x, x⟫_ℝ := by
  intro x hx hx0
  rw [inner_sub_sq_sub_smul_eq L hBsymm s x]
  exact positive_map_of_repair (fun z => ⟪L z, z⟫_ℝ)
    Y hB hρ hloss hs hpos x hx hx0

end DrumProof.ProjectionLoss
