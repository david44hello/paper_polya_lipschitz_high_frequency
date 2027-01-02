-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Group.Uniform
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Tactic

@[expose] public noncomputable section

namespace DrumProof.CompactGap

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem exists_norm_lower_bound (T : E →L[ℝ] E)
    (hcomp : IsCompactOperator (1 - T : E →L[ℝ] E))
    (hp : ∀ x : E, x ≠ 0 → 0 < ⟪T x, x⟫_ℝ) :
    ∃ a : ℝ, 0 < a ∧ ∀ x : E, a * ‖x‖ ≤ ‖T x‖ := by
  have hne : ¬ Module.End.HasEigenvalue
      ((1 - T : E →L[ℝ] E) : Module.End ℝ E) 1 := by
    intro he
    obtain ⟨x, hx⟩ := he.exists_hasEigenvector
    have heq := hx.apply_eq_smul
    change x - T x = (1 : ℝ) • x at heq
    rw [one_smul, sub_eq_self] at heq
    have hpos := hp x hx.2
    rw [heq, inner_zero_left] at hpos
    exact (lt_irrefl _) hpos
  have hanti := hcomp.antilipschitz_of_not_hasEigenvalue
    (one_ne_zero : (1 : ℝ) ≠ 0) hne
  rw [antilipschitzWith_iff_exists_mul_le_norm] at hanti
  obtain ⟨a, ha, hbound⟩ := hanti
  refine ⟨a, ha, fun x ↦ ?_⟩
  specialize hbound x
  change a * ‖x‖ ≤ ‖x - T x - (1 : ℝ) • x‖ at hbound
  rwa [one_smul, norm_sub_rev, sub_sub_cancel] at hbound

theorem norm_sq_le_mul_inner (T : E →L[ℝ] E)
    (hsym : ∀ x y : E, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
    (hnonneg : ∀ x : E, 0 ≤ ⟪T x, x⟫_ℝ)
    {d : ℝ} (hd : 0 < d) (hTd : ‖T‖ ≤ d) (x : E) :
    ‖T x‖ ^ 2 ≤ d * ⟪T x, x⟫_ℝ := by
  have hupper : ⟪T (T x), T x⟫_ℝ ≤ d * ‖T x‖ ^ 2 := by
    calc
      ⟪T (T x), T x⟫_ℝ ≤ ‖T (T x)‖ * ‖T x‖ :=
        real_inner_le_norm _ _
      _ ≤ ‖T‖ * ‖T x‖ * ‖T x‖ :=
        mul_le_mul_of_nonneg_right (T.le_opNorm (T x)) (norm_nonneg _)
      _ = ‖T‖ * ‖T x‖ ^ 2 := by rw [mul_assoc, pow_two]
      _ ≤ d * ‖T x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hTd (sq_nonneg _)
  have htest := hnonneg (d • x - T x)
  simp only [map_sub, map_smul, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, hsym (T x) x,
    real_inner_self_eq_norm_sq] at htest
  apply (mul_le_mul_iff_right₀ hd).mp
  linear_combination htest + hupper

theorem exists_spectral_gap (T : E →L[ℝ] E)
    (hsym : ∀ x y : E, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
    (hcomp : IsCompactOperator (1 - T : E →L[ℝ] E))
    (hp : ∀ x : E, x ≠ 0 → 0 < ⟪T x, x⟫_ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : E, c * ‖x‖ ^ 2 ≤ ⟪T x, x⟫_ℝ := by
  obtain ⟨a, ha, hbound⟩ := exists_norm_lower_bound T hcomp hp
  have hnonneg (x : E) : 0 ≤ ⟪T x, x⟫_ℝ := by
    by_cases hx : x = 0
    · subst x
      simp
    · exact (hp x hx).le
  let d : ℝ := ‖T‖ + 1
  have hd : 0 < d := add_pos_of_nonneg_of_pos (norm_nonneg T) zero_lt_one
  have hTd : ‖T‖ ≤ d := le_add_of_nonneg_right zero_le_one
  refine ⟨a ^ 2 / d, div_pos (pow_pos ha 2) hd, fun x ↦ ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ hd]
  calc
    a ^ 2 * ‖x‖ ^ 2 = (a * ‖x‖) ^ 2 := (mul_pow _ _ _).symm
    _ ≤ ‖T x‖ ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg ha.le (norm_nonneg x)) (hbound x) 2
    _ ≤ d * ⟪T x, x⟫_ℝ :=
      norm_sq_le_mul_inner T hsym hnonneg hd hTd x
    _ = ⟪T x, x⟫_ℝ * d := mul_comm _ _

theorem exists_spectral_gap_on_closed_submodule [CompleteSpace E]
    (T : E →L[ℝ] E)
    (hsym : ∀ x y : E, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
    (hcomp : IsCompactOperator (1 - T : E →L[ℝ] E))
    (W : Submodule ℝ E) (hw : IsClosed (W : Set E))
    (hp : ∀ x ∈ W, x ≠ 0 → 0 < ⟪T x, x⟫_ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ W, c * ‖x‖ ^ 2 ≤ ⟪T x, x⟫_ℝ := by
  let : CompleteSpace W := completeSpace_coe_iff_isComplete.mpr hw.isComplete
  let S : W →L[ℝ] W := W.orthogonalProjectionOnto.comp (T.comp W.subtypeL)
  have hinner (x y : W) :
      ⟪S x, y⟫_ℝ = ⟪T (x : E), (y : E)⟫_ℝ := by
    change ⟪W.orthogonalProjectionOnto (T (x : E)), y⟫_ℝ = _
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
  have hsymS (x y : W) : ⟪S x, y⟫_ℝ = ⟪x, S y⟫_ℝ := by
    rw [hinner, hsym]
    change ⟪(x : E), T (y : E)⟫_ℝ =
      ⟪x, W.orthogonalProjectionOnto (T (y : E))⟫_ℝ
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  have hcompS : IsCompactOperator (1 - S : W →L[ℝ] W) := by
    have heq : (1 - S : W →L[ℝ] W) =
        W.orthogonalProjectionOnto.comp
          ((1 - T : E →L[ℝ] E).comp W.subtypeL) := by
      apply ContinuousLinearMap.ext
      intro x
      change x - W.orthogonalProjectionOnto (T (x : E)) =
        W.orthogonalProjectionOnto ((x : E) - T (x : E))
      rw [map_sub, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
    rw [heq]
    exact (hcomp.comp_clm W.subtypeL).clm_comp W.orthogonalProjectionOnto
  have hpS (x : W) (hx : x ≠ 0) : 0 < ⟪S x, x⟫_ℝ := by
    rw [hinner]
    exact hp (x : E) x.property (fun h ↦ hx (Subtype.ext h))
  obtain ⟨c, hc, hgap⟩ := exists_spectral_gap S hsymS hcompS hpS
  refine ⟨c, hc, fun x hx ↦ ?_⟩
  have h := hgap ⟨x, hx⟩
  rw [hinner] at h
  exact h

end DrumProof.CompactGap
