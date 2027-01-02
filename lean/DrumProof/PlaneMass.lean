-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.PlaneParseval
public import DrumProof.WallDiscard
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open MeasureTheory Set
open scoped InnerProductSpace ENNReal FourierTransform

set_option autoImplicit false

private theorem basis_mass {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Fintype ι] {W : Submodule ℝ H} (b : OrthonormalBasis ι ℝ W)
    (x : H) (hx : x ∈ W) :
    ‖x‖^2 = ∑ i, ⟪x,(b i).val⟫_ℝ^2 :=
  (b.sum_sq_inner_left ⟨x,hx⟩).symm

private theorem span_mass {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {N : ℕ} {e : Fin N → H} (he : Orthonormal ℝ e)
    (x : H) (hx : x ∈ Submodule.span ℝ (range e)) :
    ‖x‖^2 = ∑ i, ⟪x,e i⟫_ℝ^2 := by
  have ho : Orthonormal ℝ (Module.Basis.span he.linearIndependent) := by
    convert! orthonormal_span he
    simp only [Module.Basis.span_apply]
  simpa only [Module.Basis.coe_toOrthonormalBasis,Module.Basis.span_apply] using
    basis_mass ((Module.Basis.span he.linearIndependent).toOrthonormalBasis ho) x hx

variable {m N : ℕ} {D B : Set (E m)} (hD : MeasurableSet D) (hB : MeasurableSet B)

private theorem section_fourier_mass (hf : volume D ≠ ⊤) (v : sectionSpace hD) :
    Integrable (fun ξ => ‖𝓕 (toC v.val) ξ‖^2) ∧
    (∫ ξ, ‖𝓕 (toC v.val) ξ‖^2) = ‖v‖^2 := by
  have h := plancherel_core (f := toC v.val)
    (Complex.ofRealCLM.integrable_comp (section_integrable hD hf v))
    (Complex.ofRealCLM.comp_memLp v.val)
  refine ⟨h.1,h.2.trans ?_⟩
  change (∫ x, ‖toC v.val x‖^2) = ‖v.val‖^2
  rw [output_sq (u := v.val) (Filter.EventuallyEq.refl _ _)]
  simp only [toC,Complex.norm_real,Real.norm_eq_abs,sq_abs]

private theorem plane_mass_basis (hf : volume D ≠ ⊤)
    (R : sectionSpace hD →ₗ[ℝ] sectionSpace hB)
    (T : sectionSpace hB →ₗ[ℝ] sectionSpace hD)
    (hadj : ∀ x y, ⟪R x,y⟫_ℝ = ⟪x,T y⟫_ℝ)
    {W : Submodule ℝ (sectionSpace hB)} (hW : ∀ x, R x ∈ W)
    {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℝ W) :
    let f := fun ξ => ‖R (component hD hf ξ Complex.reCLM)‖^2 +
      ‖R (component hD hf ξ Complex.imCLM)‖^2
    Integrable f ∧ (∫ ξ, f ξ) = ∑ j, ‖T (b j).val‖^2 := by
  let v := fun j => T (b j).val
  have hpair (ξ : E m) (F : ℂ →L[ℝ] ℝ) (j : ι) :
      ⟪R (component hD hf ξ F),(b j).val⟫_ℝ = F (𝓕 (toC (v j).val) ξ) := by
    rw [hadj,real_inner_comm,component_pair hD hf]
  let g := fun j ξ => ‖𝓕 (toC (v j).val) ξ‖^2
  have hg (j : ι) : Integrable (g j) := (section_fourier_mass hD hf (v j)).1
  intro f
  have he : f = fun ξ => ∑ j, g j ξ := by
    funext ξ
    unfold f
    rw [basis_mass b _ (hW _),basis_mass b (R (component hD hf ξ Complex.imCLM)) (hW _),
      ← Finset.sum_add_distrib]
    simp only [hpair,g,Complex.reCLM_apply,Complex.imCLM_apply,Complex.sq_norm,
      Complex.normSq_apply,← sq]
  rw [he]
  refine ⟨integrable_finsetSum _ (fun j _ => hg j),?_⟩
  rw [integral_finsetSum _ (fun j _ => hg j)]
  exact Finset.sum_congr rfl fun j _ => (section_fourier_mass hD hf (v j)).2

/-- The mass of the two projected plane components on B integrates to the
sum of the restricted squared norms of the orthonormal family. -/
theorem plane_mass (hBD : B ⊆ D) (hf : volume D ≠ ⊤)
    (e : Fin N → sectionSpace hD) (he : Orthonormal ℝ e) :
    let U := Submodule.span ℝ (range e)
    let _ : FiniteDimensional ℝ U := FiniteDimensional.span_of_finite ℝ (finite_range e)
    let Q := sectionRestrict hD hB
    let P := U.starProjection.toLinearMap
    let f := fun ξ => ‖Q (P (component hD hf ξ Complex.reCLM))‖^2 +
      ‖Q (P (component hD hf ξ Complex.imCLM))‖^2
    Integrable f ∧ (∫ ξ, f ξ) = ∑ i, ‖Q (e i)‖^2 := by
  intro U hU Q P f
  let R := Q.comp P
  let T := P.comp (sectionExtend hD hB hBD)
  have hadj (x : sectionSpace hD) (y : sectionSpace hB) : ⟪R x,y⟫_ℝ = ⟪x,T y⟫_ℝ := by
    exact (sectionRestrict_extend_inner hD hB hBD (P x) y).trans
      (U.inner_starProjection_left_eq_right x (sectionExtend hD hB hBD y))
  let W := U.map Q
  let b := stdOrthonormalBasis ℝ W
  have hW (x : sectionSpace hD) : R x ∈ W := ⟨P x,U.starProjection_apply_mem x,rfl⟩
  have hmem (i : Fin N) : e i ∈ U := Submodule.subset_span (mem_range_self i)
  have hfix (i : Fin N) : R (e i) = Q (e i) :=
    congrArg Q (U.starProjection_eq_self_iff.mpr (hmem i))
  obtain ⟨hi,hint⟩ := plane_mass_basis hD hB hf R T hadj hW b
  refine ⟨hi,hint.trans ?_⟩
  have hrow (j) : ‖T (b j).val‖^2 = ∑ i, ⟪Q (e i),(b j).val⟫_ℝ^2 := by
    rw [span_mass he (T (b j).val) (U.starProjection_apply_mem _)]
    apply Finset.sum_congr rfl
    intro i _
    rw [real_inner_comm,← hadj,hfix]
  simp_rw [hrow]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => (basis_mass b (Q (e i)) ⟨e i,hmem i,rfl⟩).symm

end DrumProof.Grid.Frequency
