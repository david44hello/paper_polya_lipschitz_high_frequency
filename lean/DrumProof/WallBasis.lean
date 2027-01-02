-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.WallSpectrum
public import DrumProof.SectionCore
public import DrumProof.WallEigen
public import DrumProof.FrequencyForm
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open MeasureTheory Barrier ContinuousLinearMap
open scoped InnerProductSpace

/-- Lift a unit eigenvector to the form space. Only modes of the same energy
contribute, and the form bound makes the squared error vanish. -/
private theorem wall_mode {F H : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {J : F →L[ℝ] H} (hc : ∀ y, ‖J y‖ ≤ ‖y‖) (p : FormModes J)
    {x : H} (hx : ‖x‖ = 1) {r : ℝ} (he : (1+r) • J (adjoint J x) = x) :
    0 ≤ r ∧ eigRoot (fun k => J (p.z k)) p.v x = f r • x := by
  let y := (1+r) • adjoint J x
  have hy : J y = x := (map_smul J _ _).trans he
  have hpair (z : F) : ⟪z,y⟫_ℝ = (1+r) * ⟪J z,x⟫_ℝ := by
    dsimp only [y]
    rw [real_inner_smul_right,adjoint_inner_right]
  have hn : ‖y‖^2 = 1+r := by
    rw [← real_inner_self_eq_norm_sq,hpair,hy,real_inner_self_eq_norm_sq,hx,one_pow,mul_one]
  constructor
  · have h := pow_le_pow_left₀ (norm_nonneg _) (hc y) 2
    rw [hy,hx,hn] at h
    linarith only [h]
  let e := fun k => J (p.z k)
  change eigRoot e p.v x = f r • x
  have horth (k : Fin p.N) (hk : p.v k ≠ r) : ⟪e k,x⟫_ℝ = 0 := by
    have h := p.weak k y
    rw [hpair,hy] at h
    by_contra hne
    exact hk (add_left_cancel (mul_right_cancel₀ hne h.symm))
  have hsq : f r ^ 2 = Barrier.mass r := Real.sq_sqrt (le_max_right _ _)
  have hlow : f r ^ 2 ≤ ‖eigRoot e p.v x‖^2 := by
    rw [hsq,Barrier.mass]
    refine max_le ?_ (sq_nonneg _)
    rw [eigRoot_square e p.v p.ortho]
    have h := p.bound y
    rw [hy,hx,hn,one_pow,mul_one,show (2:ℝ)-(1+r) = 1-r by ring] at h
    exact h
  have hroot : f r * ⟪eigRoot e p.v x,x⟫_ℝ = ‖eigRoot e p.v x‖^2 := by
    rw [eigRoot_pair,eigRoot_square e p.v p.ortho,Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : p.v k = r
    · rw [hk,← mul_assoc,show Real.sqrt (Barrier.mass r) = f r from rfl,← sq,hsq]
    simp [horth k hk]
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  apply le_of_sq_le_sq _ le_rfl
  rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,hx,mul_one,sq_abs,
    real_inner_smul_right,hroot]
  linarith only [hlow]

variable {m : ℕ} {D : Set (E m)} {hD : MeasurableSet D} {σ : Measure (E m)}

/-- A common Hilbert basis for the shifted wall inverse and the square
root of the occupied mass, indexed by nonnegative form energies. -/
theorem wall_spectrum_basis (ho : IsOpen D) (w : WallSpectrum hD σ) :
    ∃ (ι : Type) (b : HilbertBasis ι ℝ (sectionSpace hD)) (r : ι → ℝ),
      (∀ i, 0 ≤ r i) ∧ (∀ i, (1+r i) • w.J (adjoint w.J (b i)) = b i) ∧
      (∀ i, Barrier.eigRoot w.e w.modes.v (b i) = f (r i) • b i) := by
  let S := w.J.comp (adjoint w.J)
  have ht : IsCompactOperator S := w.compact.comp_clm (adjoint w.J)
  have he (x y : sectionSpace hD) : ⟪S x,y⟫_ℝ = ⟪adjoint w.J x,adjoint w.J y⟫_ℝ :=
    (w.J.adjoint_inner_right (adjoint w.J x) y).symm
  have hs : S.IsSymmetric := by
    intro x y
    exact (he x y).trans (w.J.adjoint_inner_left (adjoint w.J y) x)
  have hn (x : sectionSpace hD) : ⟪S x,x⟫_ℝ = ‖adjoint w.J x‖^2 :=
    (he x x).trans (real_inner_self_eq_norm_sq _)
  obtain ⟨ι,b,hb⟩ := Phase.compact_basis ht hs (fun x => by rw [hn]; exact sq_nonneg _)
  choose t _ ht' using hb
  have hp (i : ι) : 0 < t i := by
    have hk : adjoint w.J (b i) ≠ 0 := by
      intro hz
      have hmem : b i ∈ (core hD)ᗮ := by
        apply (Submodule.mem_orthogonal _ _).mpr
        intro x hx
        change ⟪(core hD).subtype ⟨x,hx⟩,b i⟫_ℝ = 0
        rw [← w.agree,← adjoint_inner_right,hz,inner_zero_right]
      rw [core_total hD ho,Submodule.mem_bot] at hmem
      exact b.orthonormal.ne_zero i hmem
    have h := hn (b i)
    rw [ht',real_inner_smul_left,real_inner_self_eq_norm_sq,b.orthonormal.norm_eq_one,
      one_pow,mul_one] at h
    rw [h]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hk)
  let r := fun i => (t i)⁻¹-1
  have hr (i : ι) : (1+r i) • w.J (adjoint w.J (b i)) = b i := by
    change (1+((t i)⁻¹-1)) • S (b i) = b i
    rw [ht',smul_smul,show 1+((t i)⁻¹-1) = (t i)⁻¹ by ring,inv_mul_cancel₀ (hp i).ne',one_smul]
  have hm (i : ι) := wall_mode w.contract w.modes (b.orthonormal.norm_eq_one i) (hr i)
  exact ⟨ι,b,r,fun i => (hm i).1,hr,fun i => (hm i).2⟩

end DrumProof.Grid.Frequency
