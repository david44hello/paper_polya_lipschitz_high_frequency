-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.ConeSequence
public import DrumProof.ConeLimit

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Filter
open scoped FourierTransform Topology

set_option autoImplicit false

namespace Cone
variable {m : ℕ} {v : E m}

private theorem error_high (p : E m → ℂ) {ξ : E m} (hξ : 1 < kin ξ) :
    error p ξ = |(p ξ).re| := by
  have hz : lowBand ξ = 0 := by
    simp [lowBand,symbol,f,max_eq_right (sub_nonpos.mpr hξ.le)]
  have he : lowBand ξ - upperPart p ξ - p ξ = -((p ξ).re : ℂ) := by
    apply Complex.ext <;> simp [hz,upperPart,hξ,Complex.mul_re,Complex.mul_im]
  rw [error,he,norm_neg,Complex.norm_real,Real.norm_eq_abs]

/-- The model error tends jointly to zero away from the kinetic threshold. -/
theorem model_limit (hv : ‖v‖ = 1) {k : ℕ → E m → ℝ}
    (hk : ∀ ξ : E m, Tendsto (fun p : ℕ × E m => 𝓕 (toC (k p.1)) p.2)
      (atTop ×ˢ 𝓝 ξ) (𝓝 1)) (ξ : E m) (hξ : kin ξ ≠ 1) :
    Tendsto (fun p : ℕ × E m => error (model v k p.1) p.2) (atTop ×ˢ 𝓝 ξ) (𝓝 0) := by
  let l := (atTop : Filter ℕ) ×ˢ 𝓝 ξ
  have hy : Tendsto (fun p : ℕ × E m => p.2) l (𝓝 ξ) := tendsto_snd
  have hkin : Continuous (kin (d := m)) := by unfold kin; fun_prop
  have ht : Tendsto (fun p : ℕ × E m => kin p.2) l (𝓝 (kin ξ)) :=
    (hkin.tendsto ξ).comp hy
  have hs : Tendsto (fun p : ℕ × E m => kin (side v p.2)) l (𝓝 (kin (side v ξ))) :=
    ((hkin.comp (show Continuous (side v) by unfold side; fun_prop)).tendsto ξ).comp hy
  have hle (y : E m) : kin (side v y) ≤ kin y := by
    rw [factor_axis hv y]
    exact le_add_of_nonneg_left (sq_nonneg _)
  by_cases hout : 1 < kin (side v ξ)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_const_nhds.eventually_lt hs hout] with p hp
    rw [error_high _ (hp.trans_le (hle p.2))]
    simp [model,cone,aperture,max_eq_right (sub_nonpos.mpr hp.le)]
  obtain ⟨z,hc,hz,hl,hh⟩ := pair_limit hv (le_of_not_gt hout) hξ
  have hr : Tendsto regular atTop (𝓝 0) := by
    unfold regular
    simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hj : Tendsto (fun p : ℕ × E m => regular p.1) l (𝓝 0) := hr.comp tendsto_fst
  let w (p : ℕ × E m) :=
    ((beta p.2 : ℂ) * pair v (regular p.1) p.2) * 𝓕 (toC (k p.1)) p.2
  have hw : Tendsto w l (𝓝 z) := by
    simpa only [w,hz,Function.comp_def,mul_one] using
      (hc.tendsto.comp (hj.prodMk_nhds hy)).mul (hk ξ)
  have hm (p : ℕ × E m) : model v k p.1 p.2 = (aperture p.1 (side v p.2) : ℂ) * w p := by
    unfold model transfer cone w
    ac_rfl
  rcases hξ.lt_or_gt with h | h
  · rw [hl h] at hw
    have he : Tendsto (fun p : ℕ × E m => ‖lowBand p.2 - w p‖) l (𝓝 0) := by
      simpa only [Function.comp_def,sub_self,norm_zero] using
        ((((low_symbol m).1.continuous.tendsto ξ).comp hy).sub hw).norm
    refine he.congr' ?_
    -- Once regular is smaller than the side gap, the aperture is exactly one.
    have hgap := hj.eventually_lt (tendsto_const_nhds.sub hs)
      (sub_pos.mpr ((hle ξ).trans_lt h))
    filter_upwards [ht.eventually_lt tendsto_const_nhds h,hgap] with p hp hg
    have ha : aperture p.1 (side v p.2) = 1 := by
      apply min_eq_left
      exact (inv_le_iff_one_le_mul₀' (by positivity : 0 < (p.1 : ℝ) + 1)).mp
        (hg.le.trans (le_max_left _ _))
    rw [error,upperPart,ite_eq_right hp.not_gt,sub_zero,hm,ha,Complex.ofReal_one,one_mul]
  -- Even at the side threshold the aperture cannot enlarge the real part.
  have hre : Tendsto (fun p => |(w p).re|) l (𝓝 0) := by
    simpa only [Function.comp_def,hh h,abs_zero] using
      ((Complex.continuous_re.tendsto z).comp hw).abs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hre
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [tendsto_const_nhds.eventually_lt ht h] with p hp
  rw [error_high _ hp,hm,Complex.re_ofReal_mul,abs_mul]
  have ha : 0 ≤ aperture p.1 (side v p.2) := by unfold aperture; positivity
  rw [abs_of_nonneg ha]
  exact mul_le_of_le_one_left (abs_nonneg _) (min_le_left _ _)

end Cone

end DrumProof.Grid.Frequency
