-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.WindowEstimate
public import DrumProof.WindowLow
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology

open Module

variable {m : ℕ} {K A B : Set (E m)} {C R δ p : ℝ} {z : ℂ}
    {x y : RealSpace m} {u : E m → ℝ}

private theorem contract_sum {a b c d : ℝ}
    (hc : 0 ≤ c) (hd : 0 ≤ d) (h : a^2 + b^2 ≤ (c^2+d^2)/50) :
    a+b ≤ exp (-1) * (c+d) := by
  apply le_trans (b := (1/3)*(c+d))
  · apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [h,sq_nonneg (a-b),sq_nonneg c,sq_nonneg d,mul_nonneg hc hd]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [exp_neg,← one_div]
  exact one_div_le_one_div_of_le (exp_pos _) exp_one_lt_three.le

private theorem contract_window (hu : u ∈ testFunctions B) (hB : B ⊆ Kᶜ)
    (ho : ∀ t ∈ A, ∀ᶠ y in 𝓝 t, u y = 1)
    (hl : ∀ t, |lap u t| ≤ C) (hp : ∀ i t, |pd i u t| ≤ C)
    (hA : MeasurableSet A) (hm : MeasurableSet B)
    (hz : GoodPole δ z)
    (he : Helmholtz K z (fourierEmbedding m x) (fourierEmbedding m y))
    (hR : 4 ≤ R) (hr : 100 * windowCost m C ≤ R/8)
    (hx : (∫ ξ in ball (0 : E m) R, ‖windowFT u x ξ‖^2) ≤ (1/10 * ‖mask hm x‖)^2)
    (hy : (∫ ξ in ball (0 : E m) R, ‖windowFT u y ξ‖^2) ≤ (1/10 * ‖mask hm y‖)^2) :
    ‖mask hA x‖ + ‖mask hA y‖ ≤ exp (-1) * (‖mask hm x‖ + ‖mask hm y‖) := by
  have ht := window_estimate hu hB ho hl hp hm sdiff_subset he
    measurableSet_ball.compl (fun _ h => window_outside hz.2.2.1 hR h)
  have hh := mul_le_mul_of_nonneg_right hr
    (add_nonneg (sq_nonneg ‖mask hm x‖) (sq_nonneg ‖mask hm y‖))
  rw [mul_assoc] at hh
  have hm' := (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 100)).trans hh
  rw [← mul_assoc, mul_comm (100:ℝ),mul_assoc] at hm'
  have ht' := le_of_mul_le_mul_left hm' (by linarith : 0 < R/8)
  apply contract_sum (norm_nonneg _) (norm_nonneg _)
  have hx' := window_lower hu hA ho x
  have hy' := window_lower hu hA ho y
  rw [← integral_add_compl (measurableSet_ball (x := (0 : E m)) (ε := R))
    (window_mass hu x).1] at hx'
  rw [← integral_add_compl (measurableSet_ball (x := (0 : E m)) (ε := R))
    (window_mass hu y).1] at hy'
  linarith only [hx',hy',hx,hy,ht']

/-- A spectral cutoff gives the fixed contraction without imposing any
differentiability on the weak solution. The cost is linear in the volume
of the enlarged band, uniformly over all allowed poles. -/
theorem window_contraction (m : ℕ) (hm : 1 ≤ m) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {K : Set (E m)} (hK : MeasurableSet K) {p : ℝ},
      volume (tube K 1) ≠ ⊤ → vol (tube K 1) ≤ p → UnitContraction hK p D := by
  obtain ⟨C,_,hs⟩ := smooth_separator m
  let R := 4 + 800 * windowCost m C
  have hc : 0 ≤ windowCost m C := by unfold windowCost; positivity
  have hR : 4 ≤ R := by dsimp [R]; linarith
  obtain ⟨D,hD,hw⟩ := window_low (m := m) R (show (0:ℝ) < 1/10 by norm_num)
  refine ⟨2*D*44002^m,by positivity,?_⟩
  intro K hK p hf hv h hh z hz i
  let n := steps h
  let A := annulus K n i.val
  let B := annulus K n (i.val+1)
  have hA : MeasurableSet A := annulus_meas hK _ _
  have hB : MeasurableSet B := annulus_meas hK _ _
  obtain ⟨u,hu,ho,hb,hl,hp⟩ := hs A B (annulus_bounded hm hf _ _) (annulus_buffer i.isLt)
  obtain ⟨hf',hv'⟩ := annulus_volume hm hf hv hh i
  obtain ⟨k,hk,U,hU⟩ := hw hB hf' u hu hb
  have hd : finrank ℝ ((Fin k → ℝ) × (Fin k → ℝ)) = k+k := by simp [finrank_prod]
  let e := (finBasisOfFinrankEq ℝ _ hd).equivFun
  refine ⟨k+k,?_,e.toLinearMap.comp (U.prodMap U),?_⟩
  · push_cast
    have hprice := hk.trans (mul_le_mul_of_nonneg_left hv' hD)
    linarith only [hprice]
  intro X Y he h0
  obtain ⟨x,rfl⟩ := reality_rep he.1
  obtain ⟨y,rfl⟩ := reality_rep he.2.1
  have heq : (U (fourierEmbedding m x),U (fourierEmbedding m y)) = 0 :=
    e.injective (by rw [map_zero]; exact h0)
  rw [annulus_real,annulus_real]
  exact contract_window hu (fun _ ht h => ht.2 (Or.inl h)) ho hl hp hA hB hz he hR
    (by dsimp [R]; linarith) (hU x (congrArg Prod.fst heq)) (hU y (congrArg Prod.snd heq))

end DrumProof.Grid.Frequency
