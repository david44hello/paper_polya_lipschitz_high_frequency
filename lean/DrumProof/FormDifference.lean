-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.AffinePath
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

open Phase

variable {X : Type} [AddCommGroup X] [Module ℝ X] {Q : X → ℝ} {δ C : ℝ}

/-- A quadratic form at two nearby points, using only its value at
the reference point and at the difference. -/
theorem quadratic_difference (hq : QuadraticOn Q) (hn : ∀ v, 0 ≤ Q v)
    (hd : 0 < δ) (hs : δ ≤ 1) (hc : 0 ≤ C)
    {x y : X} (hx : Q x ≤ C) (hy : Q (y-x) ≤ δ^2*C) :
    |Q y-Q x| ≤ 3*δ*C := by
  obtain ⟨B,_,he⟩ := hq
  let z := y-x
  have hp := hn (δ • x + z)
  have hm := hn (δ • x - z)
  have hz : Q z ≤ δ^2*C := hy
  have hw : Q y = Q (x+z) := congrArg Q (by dsimp [z]; abel)
  rw [hw]
  simp only [he,map_add,map_sub,map_smul,LinearMap.add_apply,LinearMap.sub_apply,
    LinearMap.smul_apply,smul_eq_mul] at hp hm hx hz ⊢
  have h₁ : δ^2 * C ≤ δ * C := mul_le_mul_of_nonneg_right (by nlinarith) hc
  have h₂ := mul_le_mul_of_nonneg_left hx (sq_nonneg δ)
  have h₃ := mul_le_mul_of_nonneg_left hz hd.le
  have h₄ := mul_le_mul_of_nonneg_left h₁ hd.le
  apply abs_le.mpr
  constructor
  · apply le_of_mul_le_mul_left _ hd
    have hh : 0 ≤ B z z := (hn z).trans_eq (he z)
    nlinarith only [hp,h₂,hz,mul_nonneg hd.le hh,mul_nonneg (sq_nonneg δ) hc]
  apply le_of_mul_le_mul_left _ hd
  linarith only [hm,h₂,hz,h₃,h₄]

theorem short_norm_difference {Y Z : Type} [AddCommGroup Y]
    [Module ℝ Y] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    (P : Y →ₗ[ℝ] Z) (hd : 0 < δ) (hs : δ ≤ 1) (hc : 0 ≤ C)
    {x y : Y} (hx : ‖P x‖^2 ≤ C) (hy : ‖P (y-x)‖^2 ≤ δ^2*C) :
    |‖P y‖^2-‖P x‖^2| ≤ 3*δ*C :=
  quadratic_difference (QuadraticOn.sq_norm P) (fun _ => sq_nonneg _) hd hs hc hx hy

theorem intervalMeasure_le {d : ℕ} {e : E d} (f : Frame e) (Z : Set (E d))
    {l s : ℝ} (h : l < s) : intervalMeasure Z f l s ≤ volume := by
  apply Measure.le_iff.mpr
  intro B hb
  rw [intervalMeasure,smul_apply,smul_eq_mul,
    Measure.map_apply measurable_snd hb, Measure.restrict_apply (measurable_snd hb)]
  have he : Prod.snd ⁻¹' B ∩ (f.point ⁻¹' Z ∩ (Ioc l s ×ˢ univ)) ⊆ Ioc l s ×ˢ B :=
    fun _ hz => ⟨hz.2.2.1,hz.1⟩
  apply (mul_le_mul_right (measure_mono (μ := volume) he) _).trans_eq
  rw [Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ioc,← mul_assoc,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (sub_nonneg.mpr h.le)),inv_mul_cancel₀ (sub_pos.mpr h).ne',
    ENNReal.ofReal_one,one_mul]

end DrumProof.Grid.Frequency
