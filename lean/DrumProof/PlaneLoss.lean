-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.PlaneParseval
public import DrumProof.SectionCoreMaps
public import DrumProof.WallDiscard
public import DrumProof.WallEigen
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory
open scoped ENNReal InnerProductSpace FourierTransform

set_option autoImplicit false

variable {m N : ℕ} {D B : Set (E m)}

private theorem residual_sq {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (e : Fin N → H) (he : Orthonormal ℝ e) (x : H) :
    let U := Submodule.span ℝ (Set.range e)
    let _ : FiniteDimensional ℝ U := FiniteDimensional.span_of_finite ℝ (Set.finite_range e)
    ‖x - U.starProjection x‖^2 = ‖x‖^2 - ∑ i, ⟪e i,x⟫_ℝ^2 := by
  intro U hU
  have hp : U.starProjection x = ∑ i, ⟪e i,x⟫_ℝ • e i := by
    apply Submodule.eq_starProjection_of_mem_orthogonal
    · exact U.sum_mem fun i _ => U.smul_mem _ (Submodule.subset_span (Set.mem_range_self i))
    rw [Submodule.mem_orthogonal]
    intro w hw
    induction hw using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨i,rfl⟩ := h
      rw [inner_sub_right,he.inner_right_fintype (fun j => ⟪e j,x⟫_ℝ) i,sub_self]
    | zero => exact inner_zero_left _
    | add u v _ _ hu hv => rw [inner_add_left,hu,hv,add_zero]
    | smul c u _ hu => rw [real_inner_smul_left,hu,mul_zero]
  have hn : ‖U.starProjection x‖^2 = ∑ i, ⟪e i,x⟫_ℝ^2 := by
    rw [← real_inner_self_eq_norm_sq,hp,sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left,he.inner_right_fintype (fun j => ⟪e j,x⟫_ℝ) i,sq]
  rw [Submodule.norm_sq_eq_add_norm_sq_starProjection x U,
    Submodule.starProjection_orthogonal_val,hn,add_sub_cancel_left]

variable (hD : MeasurableSet D) (hB : MeasurableSet B) (hf : volume D ≠ ⊤)
    (e : Fin N → sectionSpace hD) (he : Orthonormal ℝ e)

include he in
private theorem plane_loss_eq (ξ : E m) :
    let U := Submodule.span ℝ (Set.range e)
    let _ : FiniteDimensional ℝ U := FiniteDimensional.span_of_finite ℝ (Set.finite_range e)
    let P := U.starProjection.toLinearMap
    let r := component hD hf ξ Complex.reCLM
    let s := component hD hf ξ Complex.imCLM
    vol D - ∑ i, ‖𝓕 (toC (e i).val) ξ‖^2 = ‖r - P r‖^2 + ‖s - P s‖^2 := by
  intro U hU P r s
  change _ = ‖r - U.starProjection r‖^2 + ‖s - U.starProjection s‖^2
  rw [residual_sq e he r,residual_sq e he s,sub_add_sub_comm,← Finset.sum_add_distrib]
  unfold r s
  rw [components_total]
  simp only [component_pair,Complex.reCLM_apply,Complex.imCLM_apply,
    Complex.sq_norm,Complex.normSq_apply,← sq]

include he hf in
/-- The finite orthonormal family uses at most the full plane-wave mass. -/
theorem plane_loss_nonneg (ξ : E m) :
    0 ≤ vol D - ∑ i, ‖𝓕 (toC (e i).val) ξ‖^2 := by
  rw [plane_loss_eq hD hf e he ξ]
  exact add_nonneg (sq_nonneg _) (sq_nonneg _)

private theorem restrict_sq (x y : sectionSpace hD) :
    ‖sectionRestrict hD hB x‖^2 ≤ 2 * ‖x-y‖^2 + 2 * ‖sectionRestrict hD hB y‖^2 := by
  let Q := sectionRestrict hD hB
  have h : ‖Q x‖ ≤ ‖x-y‖ + ‖Q y‖ := by
    have ht := norm_add_le (Q (x-y)) (Q y)
    rw [← map_add,sub_add_cancel] at ht
    exact ht.trans (add_le_add_left (sectionRestrict_norm_le hD hB (x-y)) _)
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  change _ ≤ 2 * ‖x-y‖^2 + 2 * ‖Q y‖^2
  linarith only [sq_nonneg (‖x-y‖ - ‖Q y‖)]

include he in
/-- Control the volume of a measurable subset by the missing Fourier mass
and the two projected plane-wave components restricted to that subset. -/
theorem plane_loss (hBD : B ⊆ D) (ξ : E m) :
    let U := Submodule.span ℝ (Set.range e)
    let _ : FiniteDimensional ℝ U := FiniteDimensional.span_of_finite ℝ (Set.finite_range e)
    let P : sectionSpace hD →ₗ[ℝ] sectionSpace hD := U.starProjection.toLinearMap
    let Q := sectionRestrict hD hB
    vol B ≤ 2 * (vol D - ∑ i, ‖𝓕 (toC (e i).val) ξ‖^2) +
      2 * (‖Q (P (component hD hf ξ Complex.reCLM))‖^2 +
        ‖Q (P (component hD hf ξ Complex.imCLM))‖^2) := by
  intro U hU P Q
  have hb := measure_ne_top_of_subset hBD hf
  have hQ (F : ℂ →L[ℝ] ℝ) : Q (component hD hf ξ F) = component hB hb ξ F := by
    apply ext_inner_right ℝ
    intro v
    unfold Q
    rw [sectionRestrict_extend_inner hD hB hBD,real_inner_comm,component_pair,
      real_inner_comm v (component hB hb ξ F),component_pair,sectionExtend_val]
  rw [← components_total hB hb ξ,← hQ,← hQ,plane_loss_eq hD hf e he ξ]
  let r := component hD hf ξ Complex.reCLM
  let s := component hD hf ξ Complex.imCLM
  change ‖Q r‖^2 + ‖Q s‖^2 ≤ 2 * (‖r - P r‖^2 + ‖s - P s‖^2) +
    2 * (‖Q (P r)‖^2 + ‖Q (P s)‖^2)
  rw [mul_add,mul_add,add_add_add_comm (2 * ‖r - P r‖^2)]
  exact add_le_add (restrict_sq hD hB r (P r)) (restrict_sq hD hB s (P s))

end DrumProof.Grid.Frequency
