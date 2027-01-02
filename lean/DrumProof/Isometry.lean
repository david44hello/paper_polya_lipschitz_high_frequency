-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.Variational
public import DrumProof.Basic
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology

open scoped ContDiff
variable {d : ℕ}

theorem mass_orthogonal (O : E d ≃ₗᵢ[ℝ] E d) (u : E d → ℝ) :
    mass (u ∘ O) = mass u :=
  O.measurePreserving.integral_comp O.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (fun x => u x ^ 2)

theorem energy_orthogonal (O : E d ≃ₗᵢ[ℝ] E d) (u : E d → ℝ) (hu : ContDiff ℝ ∞ u) :
    energy (u ∘ O) = energy u := by
  have he (x : E d) : gradSq (u ∘ O) x = gradSq u (O x) := by
    let v := (InnerProductSpace.toDual ℝ (E d)).symm (fderiv ℝ u (O x))
    have hfd : fderiv ℝ (u ∘ O) x = (fderiv ℝ u (O x)).comp O.toContinuousLinearMap :=
      (((hu.differentiable (by simp)) (O x)).hasFDerivAt.comp x
        O.toContinuousLinearMap.hasFDerivAt).fderiv
    have hp (y : E d) : ⟪v,y⟫_ℝ = fderiv ℝ u (O x) y := InnerProductSpace.toDual_symm_apply
    have h := (((EuclideanSpace.basisFun (Fin d) ℝ).map O).sum_sq_inner_left v).trans
      ((EuclideanSpace.basisFun (Fin d) ℝ).sum_sq_inner_left v).symm
    simp only [OrthonormalBasis.map_apply, EuclideanSpace.basisFun_apply,hp] at h
    simp only [gradSq,pd,hfd,ContinuousLinearMap.comp_apply]
    exact h
  unfold energy
  simp_rw [he]
  exact O.measurePreserving.integral_comp O.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (gradSq u)

theorem orthogonal_preimage (O : E d ≃ₗᵢ[ℝ] E d) (U : Set (E d)) :
    O.symm ⁻¹' U = O '' U := by
  ext x
  constructor
  · exact fun h => ⟨_,h,O.apply_symm_apply x⟩
  · rintro ⟨y,hy,rfl⟩
    simpa using hy

theorem eigenvalue_orthogonal (O : E d ≃ₗᵢ[ℝ] E d) (U : Set (E d)) (n : ℕ) :
    eigenvalue (O '' U) n = eigenvalue U n := by
  have h := eigenvalue_eq_of_transport (g := O.symm) (g' := O)
    O.apply_symm_apply O.symm_apply_apply
    O.symm.toContinuousLinearEquiv.contDiff O.toContinuousLinearEquiv.contDiff
    zero_lt_one zero_lt_one (A := U) (B := O '' U)
    (fun x => by rw [← orthogonal_preimage]; rfl)
    (fun u _ => by simpa using mass_orthogonal O.symm u)
    (fun u hu => by simpa using energy_orthogonal O.symm u hu.1)
    (fun u _ => by simpa using mass_orthogonal O u)
    (fun u hu => by simpa using energy_orthogonal O u hu.1) n
  simpa using h

theorem StrictPolya.orthogonal {U : Set (E d)} (h : StrictPolya U)
    (O : E d ≃ₗᵢ[ℝ] E d) : StrictPolya (O '' U) := by
  have hv : vol (O '' U) = vol U := by
    unfold vol
    rw [← orthogonal_preimage, O.symm.measurePreserving.measure_preimage_emb
      O.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding]
  intro k hk
  have hc : count (O '' U) (k^2) = count U (k^2) := by
    simp [count,eigenvalue_orthogonal]
  rw [deficit,hv,hc]
  exact h k hk

theorem StrictPolya.dilate {U : Set (E d)} (h : StrictPolya U)
    {r : ℝ} (hr : 0 < r) : StrictPolya (dilateSet r U) := by
  intro k hk
  rw [deficit,vol_dilateSet hr,count_dilateSet hr,← mul_pow]
  have hh := h (r*k) (mul_pos hr hk)
  rw [deficit,mul_pow,mul_pow] at hh
  rw [mul_pow]
  linarith

end DrumProof
