-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.BarrierForm
public import DrumProof.FormCompact
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open MeasureTheory Set Real Filter Metric Module
open scoped ENNReal

set_option autoImplicit false

/-- Positivity forces at least half the Fourier mass into the ball of radius 1 + δ⁻¹. -/
private theorem wall_ball_mass {m : ℕ} {D : Set (E m)} {hD : MeasurableSet D}
    {σ : Measure (E m)} {δ : ℝ} {v : sectionSpace hD} (hv : v ∈ core hD) (hd : 0 < δ)
    (hp : 0 < ‖v‖^2 - δ * (2 * ‖v‖^2 - barrierForm σ v)) :
    ‖v‖^2 ≤ 2 * ∫ ξ in ball (0 : E m) (1 + δ⁻¹), ‖amplitude v.val ξ‖^2 := by
  obtain ⟨u,hu,he⟩ := hv
  have hmass : mass u = ‖v‖^2 := (output_sq (u := v.val) he.symm).symm
  have hE : δ * energy u < mass u := by
    have hσ : 0 ≤ ∫ x, u x ^ 2 ∂σ := integral_nonneg fun _ => sq_nonneg _
    rw [barrier_eq σ hu he,hmass,sub_pos] at hp
    rw [hmass]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ hd.le) hp
    linarith only [hσ,sq_nonneg ‖v‖]
  let A := ball (0 : E m) (1 + δ⁻¹)
  have h₁ := (amplitude_mass hu).1.norm.integrable_sq
  obtain ⟨hi,hi'⟩ := amplitude_energy hu
  have h₀ : 2 * (∫ ξ in Aᶜ, ‖amplitude u ξ‖^2) ≤ δ * energy u := by
    rw [← inv_mul_le_iff₀ hd,← mul_assoc,← integral_const_mul,← hi']
    apply le_trans _ (setIntegral_le_integral (s := Aᶜ) hi
      (Eventually.of_forall fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)))
    apply setIntegral_mono_on (h₁.const_mul (δ⁻¹ * 2)).integrableOn hi.integrableOn
      measurableSet_ball.compl
    intro ξ hξ
    have h : 1 + δ⁻¹ ≤ ‖ξ‖ := not_lt.mp (mt mem_ball_zero_iff.mpr hξ)
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    nlinarith only [h,sq_nonneg (‖ξ‖ - 1)]
  have ht := (integral_add_compl (show MeasurableSet A from measurableSet_ball) h₁).trans
    (amplitude_mass hu).2
  rw [← amplitude_congr he,← hmass]
  unfold A at *
  linarith only [ht,h₀,hE]

/-- At each positive scale the shifted wall form has bounded positive index
on every inner product space embedded isometrically in the core. -/
theorem wall_finite_rank_of_isometry {m : ℕ} {D : Set (E m)} {hD : MeasurableSet D}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (hf : volume D ≠ ⊤) (σ : Measure (E m)) (j : H →ₗᵢ[ℝ] sectionSpace hD)
    (hj : ∀ x, j x ∈ core hD) :
    Barrier.FiniteIndexAtAllScales j.toLinearMap
      (fun x => 2 * ‖j x‖^2 - barrierForm σ (j x)) := by
  intro δ hd
  let A := ball (0 : E m) (1 + δ⁻¹)
  refine ⟨⌊2 * (vol A * (((2*π)^m)⁻¹ * vol D))⌋₊,?_⟩
  intro U hU hp
  apply Nat.le_floor
  let n := finrank ℝ U
  let b := stdOrthonormalBasis ℝ U
  let v : Fin n → sectionSpace hD := fun i => j (b i).val
  have ho : Orthonormal ℝ v := b.orthonormal.comp_linearIsometry (j.comp U.subtypeₗᵢ)
  have hi (i) : Integrable (fun ξ => ‖amplitude (v i).val ξ‖^2) :=
    (amplitude_L2 (section_integrable hD hf _) (Lp.memLp _)).1.norm.integrable_sq
  have h i : (1:ℝ) ≤ 2 * ∫ ξ in A, ‖amplitude (v i).val ξ‖^2 := by
    have hn : (b i).val ≠ 0 := fun he => b.orthonormal.ne_zero i (Subtype.ext he)
    have hw := wall_ball_mass (v := v i) (hj _) hd (hp _ (b i).property hn)
    simpa only [ho.norm_eq_one,one_pow] using hw
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,← Finset.mul_sum,
    ← integral_finsetSum _ (fun i _ => (hi i).integrableOn)] at hsum
  have hc : IntegrableOn (fun _ => ((2*π)^m)⁻¹ * vol D) A volume :=
    integrableOn_const measure_ball_lt_top.ne
  have ht := integral_mono (integrable_finsetSum _ (fun i _ => (hi i).integrableOn)) hc
    (finite_bessel hD hf ho)
  rw [setIntegral_const,smul_eq_mul] at ht
  exact hsum.trans (mul_le_mul_of_nonneg_left ht (by norm_num))

end DrumProof.Grid.Frequency
