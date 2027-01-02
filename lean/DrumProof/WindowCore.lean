-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.WindowExterior
public import DrumProof.WindowContraction
public import DrumProof.ScaledLayers
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology

variable {m : ℕ} {K S : Set (E m)} {h C p γ : ℝ} {z : ℂ}

private theorem remove_gap {a b c W : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hw : 0 ≤ W) (hh : 1 + 5 * W ≤ h)
    (ha : exp (-2000*h)^2 / 5 * a^2 ≤ W * (b^2+c^2)) :
    a ≤ exp (2500*h) * (b+c) := by
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < exp (-2000*h)^2 / 5 by positivity)
  apply ha.trans
  have hm : W ≤ exp (1000*h) / 5 := by linarith only [hh,hw,add_one_le_exp (1000*h)]
  rw [mul_pow,← mul_assoc,div_mul_eq_mul_div,← exp_natCast_mul,← exp_natCast_mul,← exp_add,
    show (2:ℕ) * (-2000*h) + (2:ℕ) * (2500*h) = (1000:ℝ)*h by push_cast; ring]
  exact mul_le_mul hm (by nlinarith only [mul_nonneg hb hc]) (by positivity) (by positivity)

/-- A far-field estimate uniform in the core. Only the first scale
depends on dimension through the derivative bounds of a unit cutoff. -/
theorem cut_above (hs : Separators m C) (hK : MeasurableSet K)
    (hh : 1 + 5 * windowCost m C ≤ h)
    (hz : GoodPole (exp (-2000*h)) z)
    {x y : FourierSpace m} (he : Helmholtz K z x y) :
    ‖residual (hK.union (tube_measurable K (14004*h))) x‖ ≤
      exp (2500*h) * annulusNorm hK (steps h) 0 x y := by
  have hw : 0 ≤ windowCost m C := by unfold windowCost; positivity
  have ht : 1 ≤ h := by linarith
  have hn : 1 ≤ steps h := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have hu : 7000*h ≤ (steps h:ℝ) := Nat.le_ceil _
    rw [h0,Nat.cast_zero] at hu
    linarith)
  have hr : 2*(steps h : ℝ)+2 ≤ 14004*h := by
    unfold steps
    linarith only [ht,Nat.ceil_lt_add_one (by linarith : 0 ≤ 7000*h)]
  have hd : (K ∪ tube K (14004*h))ᶜ ⊆ (K ∪ tube K (2*(steps h:ℝ)+2))ᶜ := by
    apply compl_subset_compl.mpr
    refine union_subset_union_right _ ?_
    unfold tube
    exact iUnion₂_mono fun _ _ => ball_subset_ball hr
  obtain ⟨u,rfl⟩ := reality_rep he.1
  obtain ⟨v,rfl⟩ := reality_rep he.2.1
  rw [residual_real,(fourierEmbedding m).norm_map,annulus_real]
  refine remove_gap (norm_nonneg _) (norm_nonneg _) hw hh ?_
  exact (mul_le_mul_of_nonneg_left (mask_sq_mono _ u _ hd)
    (by positivity : 0 ≤ exp (-2000*h)^2 / 5)).trans (window_annulus hs hK hn hz he)

/-- The constants can be chosen before the measurable set K and the pole. -/
theorem uniform_local (m : ℕ) (hm : 1 ≤ m) :
    ∃ B L : ℝ, 0 ≤ B ∧ 0 ≤ L ∧
    ∀ {K : Set (E m)} (hK : MeasurableSet K) {p : ℝ},
      volume (tube K 1) ≠ ⊤ → vol (tube K 1) ≤ p → LocalEstimate hK p B L := by
  obtain ⟨C,_,hs⟩ := smooth_separator m
  obtain ⟨D,hD,hu⟩ := window_contraction m hm
  let d := 1 + 5 * windowCost m C
  have hd : 1 ≤ d := le_add_of_nonneg_right (by unfold windowCost; positivity)
  have hp := zero_lt_one.trans_le hd
  refine ⟨7001*D*d^(m+1),14004*d,by positivity,by positivity,?_⟩
  intro K hK p hf hv
  exact local_scaled hK ((vol_nonneg _).trans hv) hD hd (hu hK hf hv)
    (fun _ hh _ hz _ _ he => cut_above hs hK hh hz he)

/-- Relative approximation of the original exterior output. No smoothness,
null boundary or connectedness assumption on the measurable core is needed. -/
theorem uniform_core (m : ℕ) (hm : 1 ≤ m) (hg : 0 < γ) (hg' : γ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {K S : Set (E m)} (hK : MeasurableSet K) (hS : MeasurableSet S),
      K ⊆ S → volume S ≠ ⊤ → volume (tube K 1) ≠ ⊤ →
      ∀ {p : ℝ}, vol (tube K 1) ≤ p → ∀ Z : Set (E m), CoreApprox hS (hS.diff hK) Z γ (C*p) := by
  obtain ⟨B,L,hb,hl,he⟩ := uniform_local m hm
  refine ⟨(1400000*B+tubeCost m L)*rankIntegral m γ,?_,?_⟩
  · have := rankIntegral_nonneg m γ
    have := pack_pos m
    have := weyl_pos (m+1)
    unfold tubeCost nearConstant
    positivity
  intro K S hK hS hk hv hf p hp Z
  exact core_of_local hK hS hk hv hg hg' hm hf hp hl hb (he hK hf hp) Z

end DrumProof.Grid.Frequency
