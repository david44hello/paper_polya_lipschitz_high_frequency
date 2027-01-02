-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.LocalWindow

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

namespace Local

private lemma mask_bound {m : ℕ} {S : Set (E m)} (hS : MeasurableSet S) (u : RealSpace m) :
    ‖mask hS u‖ ≤ ‖u‖ := by
  rw [← section_real]
  exact ((sectionMetric hS).restriction _).trans_eq ((fourierEmbedding m).norm_map _)

/-- Young's inequality bounds the change in squared norm in either direction. -/
private lemma sq_change {m : ℕ} {t w d : ℝ} {u v : RealSpace m} (ht : 0 < t)
    (hu : ‖u‖ ≤ w) (hd : ‖u-v‖ ≤ d) :
    |‖u‖^2 - ‖v‖^2| ≤ t/16*w^2 + (1+16/t)*d^2 := by
  have h₁ := (abs_norm_sub_norm_le u v).trans hd
  have h₂ : ‖u‖ + ‖v‖ ≤ 2*w + d := by linarith only [hu,(abs_le.mp h₁).1]
  have h₀ := add_nonneg (norm_nonneg u) (norm_nonneg v)
  have hy := two_mul_le_add_mul_sq (a := w) (b := d) (show 0 < t/16 by positivity)
  rw [inv_div] at hy
  rw [sq_sub_sq,abs_mul,abs_of_nonneg h₀]
  linarith only [hy,mul_le_mul h₂ h₁ (abs_nonneg _) (h₀.trans h₂)]

/-- Transfer the estimate on the cut input to the cut outputs, charging both commutators. -/
theorem pass_estimate {m : ℕ} {S D : Set (E m)} (hS : MeasurableSet S) (hD : MeasurableSet D)
    {c t : ℝ} (ht : 0 < t) (hc : 0 ≤ c) (hc' : c ≤ 1) (A N : Operator m)
    (ha : ∀ v, ‖A v‖ ≤ ‖v‖) (hn : ∀ v, ‖N v‖ ≤ ‖v‖)
    (g : RealSpace m) (x : E m) (R : ℝ) {z : ℝ}
    (h : massOn (hS.inter (show MeasurableSet (ball x R) from measurableSet_ball)) (A (cut x R g)) +
      c * massOn (hD.inter (show MeasurableSet (ball x R) from measurableSet_ball)) (A (cut x R g)) ≤
        ‖N (cut x R g)‖^2 + t/4*‖cut x R g‖^2 + z) :
    massOn hS (cut x R (A g)) + c * massOn hD (cut x R (A g)) ≤
      ‖cut x R (N g)‖^2 + t/2*‖cut x R g‖^2 + z + (4+128/t)*(cost A R g x + cost N R g x) := by
  have hB : MeasurableSet (ball x R) := measurableSet_ball
  let loss (T : Operator m) := t/16*‖cut x R g‖^2 + (1+16/t)*cost T R g x
  have hA {U : Set (E m)} (hU : MeasurableSet U) :
      massOn hU (cut x R (A g)) ≤ massOn (hU.inter hB) (A (cut x R g)) + loss A := by
    have he : mask hU (cut x R (A g)) = mask (hU.inter hB) (cut x R (A g)) := by
      unfold cut
      apply Lp.ext
      filter_upwards [mask_ae hU (mask hB (A g)),mask_ae (hU.inter hB) (mask hB (A g)),
        mask_ae hB (A g)] with y h₁ h₂ h₃
      rw [h₁,h₂]
      by_cases hu : y ∈ U <;> by_cases hb : y ∈ ball x R <;> simp [hu,hb,h₃]
    have hd := mask_bound (hU.inter hB) (A (cut x R g) - cut x R (A g))
    rw [map_sub] at hd
    have hm : |massOn (hU.inter hB) (A (cut x R g)) - massOn hU (cut x R (A g))| ≤
        loss A := by
      rw [massOn,massOn,he]
      exact sq_change ht ((mask_bound _ _).trans (ha _)) hd
    linarith only [(abs_le.mp hm).1]
  have hN : |‖N (cut x R g)‖^2 - ‖cut x R (N g)‖^2| ≤ loss N :=
    sq_change ht (hn _) le_rfl
  have hl (T : Operator m) : 0 ≤ loss T := by unfold loss cost; positivity
  have hb : 2 * (loss A + loss N) ≤
      t/4*‖cut x R g‖^2 + (4+128/t)*(cost A R g x + cost N R g x) := by
    have hp : 0 ≤ cost A R g x + cost N R g x := by unfold cost; positivity
    dsimp only [loss]
    simp only [div_eq_mul_inv _ t]
    linarith only [hp,mul_nonneg (inv_nonneg.mpr ht.le) hp]
  linarith only [h,hA hS,mul_le_mul_of_nonneg_left (hA hD) hc,
    mul_le_of_le_one_left (hl A) hc',(abs_le.mp hN).2,hl N,hb]

/-- A test vanishing after masking leaves only approximation and commutator errors. -/
lemma test_error {m : ℕ} {S : Set (E m)} (hS : MeasurableSet S) (B : Operator m)
    (g : RealSpace m) (x : E m) (R : ℝ) (u : RealSpace m) {δ : ℝ}
    (h0 : mask hS (cut x R (B g)) = 0)
    (h : ‖u - B (cut x R g)‖ ≤ δ*‖cut x R g‖) :
    massOn hS u ≤ 2*δ^2 * ‖cut x R g‖^2 + 2*cost B R g x := by
  have hm := mask_bound hS (u - cut x R (B g))
  rw [map_sub,h0,sub_zero] at hm
  have hu := hm.trans ((norm_sub_le_norm_sub_add_norm_sub u (B (cut x R g)) _).trans
    (add_le_add h le_rfl))
  unfold massOn cost
  refine (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans (add_sq_le.trans ?_)
  rw [mul_pow,mul_add,← mul_assoc]

end Local

end DrumProof.Grid.Frequency
