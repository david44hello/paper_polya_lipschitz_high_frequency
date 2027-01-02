-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.CayleyGraph
public import DrumProof.UnitaryGenerator
public import DrumProof.Multiplicity
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Phase
open Matrix Filter CayleyGraph UnitaryGenerator
open Complex (I)
open scoped Matrix.Norms.Operator ComplexOrder Topology Classical

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev Vec (n : ℕ) := Fin n → ℂ
variable {n : ℕ}

/-- Momentum P and position X in reciprocal metric coordinates. -/
structure Frame (P X : Mat n) : Prop where
  wronskian : Pᴴ * X = Xᴴ * P
  independent : ∀ v : Vec n, P *ᵥ v = 0 → X *ᵥ v = 0 → v = 0

theorem frame_nullity {P X : Mat n} (h : Frame P X)
    (e : Vec n ≃ₗ[ℂ] Vec n) (θ : Fin n → ℝ) (ht : ∀ i, 0 ≤ θ i)
    (hu : ∀ v i, e (cayleyU P X *ᵥ v) i = turn (θ i) * e v i) :
    Module.finrank ℂ (LinearMap.ker X.mulVecLin) =
      (Finset.univ.filter fun i => ∃ m : ℕ, θ i = m * Real.pi).card := by
  have hunit := isUnit_zMinus h.wronskian h.independent
  refine solution_nullity X.mulVecLin (cayleyU P X).mulVecLin (zMinus P X).mulVecLin e
    ⟨mulVec_injective_iff_isUnit.mpr hunit,mulVec_surjective_iff_isUnit.mpr hunit⟩ θ ht hu ?_
  intro v
  change cayleyU P X *ᵥ (zMinus P X *ᵥ v) - zMinus P X *ᵥ v = (2 * I) • (X *ᵥ v)
  rw [mulVec_mulVec,(cayleyU_spec_of_isUnit h.wronskian hunit).2.2,← sub_mulVec]
  have he : zPlus P X - zMinus P X = (2 * I) • X := by
    rw [zPlus,zMinus,mul_smul,two_smul]
    abel
  rw [he,smul_mulVec]

def wave (P X : ℝ → Mat n) (t : ℝ) := cayleyU (P t) (X t)

variable {P X : ℝ → Mat n} {t : ℝ} {M C : Mat n}

theorem coordinate_derivatives (hp : HasDerivAt P (-(M+C) * X t) t)
    (hx : HasDerivAt X (M * P t) t) :
    HasDerivAt (fun s => zPlus (P s) (X s))
      (I • (M * zPlus (P t) (X t)) + (I/2) • (C * (zPlus (P t) (X t) - zMinus (P t) (X t)))) t ∧
    HasDerivAt (fun s => zMinus (P s) (X s))
      ((-I) • (M * zMinus (P t) (X t)) + (I/2) • (C * (zPlus (P t) (X t) - zMinus (P t) (X t)))) t := by
  have hi := hx.const_smul I
  have he : zPlus (P t) (X t) - zMinus (P t) (X t) = (2 * I) • X t := by
    rw [zPlus,zMinus,mul_smul,two_smul]; abel
  have hc : (I/2) • (C * (zPlus (P t) (X t) - zMinus (P t) (X t))) = -(C * X t) := by
    rw [he,mul_smul_comm,smul_smul,show I/2 * (2 * I) = -1 by
      rw [← Complex.I_mul_I]; ring,neg_one_smul]
  rw [hc]
  constructor
  · convert hp.add hi using 1
    all_goals try rfl
    simp only [zPlus,mul_add,mul_smul_comm,smul_add,smul_smul,Complex.I_mul_I,
      neg_one_smul,neg_mul,add_mul]
    abel
  · convert hp.sub hi using 1
    all_goals try rfl
    simp only [zMinus,mul_sub,mul_smul_comm,smul_sub,neg_smul,smul_smul,Complex.I_mul_I,
      one_smul,neg_mul,add_mul]
    abel

/-- The actual derivative of the boundary unitary. No derivative of an eigenbasis
is required in this identity. -/
theorem wave_derivative (h : ∀ᶠ s in 𝓝 t, Frame (P s) (X s))
    (hp : HasDerivAt P (-(M+C) * X t) t) (hx : HasDerivAt X (M * P t) t) :
    DifferentiableAt ℝ (wave P X) t ∧
    (-I) • ((wave P X t)ᴴ * deriv (wave P X) t) =
      (wave P X t)ᴴ * M * wave P X t + M +
        (2 : ℂ)⁻¹ • ((1-wave P X t)ᴴ * C * (1-wave P X t)) := by
  let Z := fun s => zMinus (P s) (X s)
  let Y := fun s => zPlus (P s) (X s)
  have ht := h.self_of_nhds
  have hz : IsUnit (Z t) := isUnit_zMinus ht.wronskian ht.independent
  obtain ⟨h₁,h₂,h₃⟩ := cayleyU_spec_of_isUnit ht.wronskian hz
  obtain ⟨dy,dz⟩ := coordinate_derivatives hp hx
  have hi : DifferentiableAt ℝ (fun s => (Z s)⁻¹) t := by
    simp_rw [Matrix.nonsing_inv_eq_ringInverse]
    exact (differentiableAt_inverse hz).comp t dz.differentiableAt
  have hu : DifferentiableAt ℝ (wave P X) t := dy.differentiableAt.mul hi
  have he : Y =ᶠ[𝓝 t] wave P X * Z := by
    filter_upwards [h] with s hs
    exact (cayleyU_spec hs.wronskian hs.independent).2.2.symm
  have de := dy.unique ((hu.hasDerivAt.mul dz).congr_of_eventuallyEq he)
  refine ⟨hu,?_⟩
  exact generator_identity h₁ (Matrix.mul_nonsing_inv (Z t) ((isUnit_iff_isUnit_det _).mp hz))
    h₃.symm rfl rfl de

end DrumProof.Phase
