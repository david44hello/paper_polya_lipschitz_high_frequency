-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.CompactBasis
public import DrumProof.WallSaving
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Barrier
open Module Real
open scoped InnerProductSpace

variable {F H : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Modes below one in the completed form domain. The norm in F is the
sum in squares of the volume norm and the form energy. J gives the
volume representative. The test identity is valid throughout F. -/
structure FormModes (J : F →L[ℝ] H) where
  N : ℕ
  z : Fin N → F
  v : Fin N → ℝ
  pos : ∀ i, 0 ≤ v i
  lt : ∀ i, v i < 1
  ortho : Orthonormal ℝ (fun i => J (z i))
  weak : ∀ i x, ⟪z i,x⟫_ℝ = (1 + v i) * ⟪J (z i),J x⟫_ℝ
  bound : ∀ x, 2*‖J x‖^2 - ‖x‖^2 ≤ ∑ i, mass (v i) * ⟪J (z i),J x⟫_ℝ^2

variable {J : F →L[ℝ] H}

theorem FormModes.norm_sq (w : FormModes J) (i : Fin w.N) : ‖w.z i‖^2 = 1 + w.v i := by
  rw [← real_inner_self_eq_norm_sq,w.weak,real_inner_self_eq_norm_sq,w.ortho.norm_eq_one]
  ring

private theorem rescale_mass {r x : ℝ} (hr : 1/2 < r) :
    (2*r-1)*x^2 = mass (r⁻¹-1) * ((√r)⁻¹ * (r*x))^2 := by
  have hp : 0 < r := by linarith
  have hu : r⁻¹ < 2 := (inv_lt_iff_one_lt_mul₀ hp).mpr (by linarith)
  rw [mass,max_eq_left (by linarith : 0 ≤ 1-(r⁻¹-1)),mul_pow,inv_pow,sq_sqrt hp.le]
  field_simp
  ring

/-- Normalize the chosen directions in the volume metric and translate
their eigenvalues for the shifted inverse back to the original form. -/
theorem form_modes_of_slice (hJ : ∀ y, ‖J y‖ ≤ ‖y‖)
    {N : ℕ} (b : Fin N → F) (r : Fin N → ℝ)
    (hb : Orthonormal ℝ b) (hr : ∀ i, 1/2 < r i)
    (he : ∀ i x, ⟪J (b i),J x⟫_ℝ = r i * ⟪b i,x⟫_ℝ)
    (hs : ∀ x, 2*‖J x‖^2 - ‖x‖^2 ≤ ∑ i, (2*r i-1)*⟪b i,x⟫_ℝ^2) :
    Nonempty (FormModes J) := by
  let z := fun i => (√(r i))⁻¹ • b i
  have hp (i) : 0 < r i := by linarith only [hr i]
  have hn (i) : ‖J (b i)‖^2 = r i := by
    simpa only [real_inner_self_eq_norm_sq,hb.norm_eq_one,one_pow,mul_one] using he i (b i)
  have hu (i) : r i ≤ 1 := by
    rw [← hn]
    simpa only [hb.norm_eq_one,one_pow] using pow_le_pow_left₀ (norm_nonneg _) (hJ (b i)) 2
  have hz (i) (x : F) :
      ⟪J (z i),J x⟫_ℝ = (√(r i))⁻¹ * (r i * ⟪b i,x⟫_ℝ) := by
    dsimp only [z]
    rw [map_smul,real_inner_smul_left,he]
  have ho : Orthonormal ℝ (fun i => J (z i)) := by
    constructor
    · intro i
      have h : ‖J (z i)‖^2 = 1 := by
        rw [← real_inner_self_eq_norm_sq,hz]
        dsimp only [z]
        rw [real_inner_smul_right,real_inner_self_eq_norm_sq,hb.norm_eq_one,one_pow,mul_one,
          ← mul_assoc,mul_comm _ (r i),mul_assoc,← sq,inv_pow,sq_sqrt (hp i).le,
          mul_inv_cancel₀ (hp i).ne']
      exact (sq_eq_one_iff.mp h).resolve_right (by linarith only [norm_nonneg (J (z i))])
    intro i k hik
    change ⟪J (z i),J (z k)⟫_ℝ = 0
    rw [hz]
    dsimp only [z]
    rw [real_inner_smul_right,hb.2 hik]
    ring
  refine ⟨⟨N,z,fun i => (r i)⁻¹-1,?_,?_,ho,?_,?_⟩⟩
  · intro i
    exact sub_nonneg.mpr ((one_le_inv₀ (hp i)).mpr (hu i))
  · intro i
    have ht : (r i)⁻¹ < 2 := (inv_lt_iff_one_lt_mul₀ (hp i)).mpr (by linarith only [hr i])
    linarith
  · intro i x
    rw [hz]
    dsimp only [z]
    rw [real_inner_smul_left,show 1+((r i)⁻¹-1) = (r i)⁻¹ by ring,
      mul_left_comm,← mul_assoc (r i)⁻¹,inv_mul_cancel₀ (hp i).ne',one_mul]
  intro x
  refine (hs x).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  rw [hz]
  exact rescale_mass (hr i)

end DrumProof.Barrier
