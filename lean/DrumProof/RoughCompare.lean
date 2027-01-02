-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.LocalTests
public import DrumProof.LocalWeighted
public import DrumProof.ConeActions
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter
open scoped ENNReal

set_option autoImplicit false

namespace Rough

private theorem root_close {m : ℕ} {p : E m → ℂ} {s : ℝ} (hs : 0 < s)
    (hn : ∀ ξ, kin ξ ≤ 1 → ‖p ξ - 1‖ ≤ s)
    {x z : FourierSpace m} (hz : ∀ᵐ ξ, z ξ = p ξ * x ξ) :
    ‖root m x - root m z‖ ≤ s*‖x‖ := by
  rw [norm_sub_rev,← map_sub]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [root_ae (z-x),Lp.coeFn_sub z x,hz] with ξ hr he h
  rw [hr,he,Pi.sub_apply,h]
  rcases le_or_gt (kin ξ) 1 with hk|hk
  · rw [← sub_one_mul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (symbol_bounds ξ).1,norm_mul]
    exact (mul_le_of_le_one_left (by positivity) (symbol_bounds ξ).2).trans
      (mul_le_mul_of_nonneg_right (hn ξ hk) (norm_nonneg _))
  rw [show symbol ξ = 0 by simp [symbol,f,max_eq_right (sub_nonpos.mpr hk.le)],
    zero_smul,norm_zero]
  exact mul_nonneg hs.le (norm_nonneg _)

private theorem upper_le {m : ℕ} {s W : ℝ} (hs : 0 < s)
    {g g' : RealSpace m} (hw : ‖g‖ ≤ W) {z : FourierSpace m}
    (hz : ∀ᵐ ξ, ‖z ξ‖ ≤ ‖fourierEmbedding m g ξ‖)
    (he : ‖z - fourierEmbedding m g'‖ ≤ s*W) :
    Local.upperEnergy g' ≤ Local.upperEnergy g + (2*s+s^2)*W^2 := by
  let D := {ξ : E m | 1 < kin ξ}
  have hD : MeasurableSet D := measurableSet_lt measurable_const (by unfold kin; fun_prop)
  let U (x : FourierSpace m) := ((Lp.memLp x).indicator hD.nullMeasurableSet).toLp _
  have hU (x : FourierSpace m) : ⇑(U x) =ᵐ[volume] D.indicator x :=
    ((Lp.memLp x).indicator hD.nullMeasurableSet).coeFn_toLp
  have hsq (u : RealSpace m) : Local.upperEnergy u = ‖U (fourierEmbedding m u)‖^2 := by
    rw [Local.upperEnergy,← norm_integral]
    apply integral_congr_ae
    filter_upwards [hU (fourierEmbedding m u)] with ξ h
    rw [h]
    by_cases hk : 1 < kin ξ <;> simp [D,indicator,hk]
  let x := fourierEmbedding m g
  let y := fourierEmbedding m g'
  have hx : ‖U x‖ ≤ W := by
    refine le_trans (b := ‖x‖) ?_ (((fourierEmbedding m).norm_map g).le.trans hw)
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hU x] with ξ h
    rw [h]
    by_cases hk : ξ ∈ D <;> simp [hk]
  have hu : ‖U z‖ ≤ ‖U x‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hU z,hU x,hz] with ξ h₁ h₂ h
    rw [h₁,h₂]
    by_cases hk : ξ ∈ D
    · rw [indicator_of_mem hk,indicator_of_mem hk]
      exact h
    simp [hk]
  have hd : ‖U z - U y‖ ≤ s*W := by
    refine le_trans (b := ‖z-y‖) ?_ he
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Lp.coeFn_sub (U z) (U y),Lp.coeFn_sub z y,hU z,hU y] with ξ h h' h₁ h₂
    rw [h,h',Pi.sub_apply,Pi.sub_apply,h₁,h₂]
    by_cases hk : ξ ∈ D <;> simp [hk]
  have hy := (norm_le_norm_add_norm_sub (U z) (U y)).trans (add_le_add hu hd)
  have hW := (norm_nonneg _).trans hw
  rw [hsq,hsq]
  refine (pow_le_pow_left₀ (norm_nonneg _) hy 2).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hx (show 0 ≤ 2*s*W by positivity)]

/-- A contractive Fourier multiplier close to one on the lower band preserves
the root action and controls the increase of upper-band energy up to the L² error. -/
theorem compare {m : ℕ} {p : E m → ℂ} {s : ℝ} (hs : 0 < s) (hp' : Continuous p)
    (hp : ∀ ξ, ‖p ξ‖ ≤ 1) (hn : ∀ ξ, kin ξ ≤ 1 → ‖p ξ - 1‖ ≤ s)
    (g g' : RealSpace m) (W : ℝ) (hw : ‖g‖ ≤ W)
    (he : ∀ y : FourierSpace m,
      (∀ᵐ ξ, y ξ = p ξ * fourierEmbedding m g ξ - fourierEmbedding m g' ξ) → ‖y‖ ≤ s*W)
    (A : Local.Operator m) (ha : ∀ u, fourierEmbedding m (A u) = root m (fourierEmbedding m u)) :
    ‖g'‖ ≤ (1+s)*W ∧
    ‖A g - A g'‖ ≤ 2*s*W ∧
    Local.upperEnergy g' ≤ Local.upperEnergy g + (2*s+s^2)*W^2 := by
  let x := fourierEmbedding m g
  let y := fourierEmbedding m g'
  have hm : MemLp p ⊤ := memLp_top_of_bound hp'.aestronglyMeasurable 1 (Eventually.of_forall hp)
  have hm' : MemLp (fun ξ => p ξ * x ξ) 2 := hm.mul (Lp.memLp x)
  let z := hm'.toLp _
  have hz : ∀ᵐ ξ, z ξ = p ξ * x ξ := hm'.coeFn_toLp
  have hd : ‖z-y‖ ≤ s*W := by
    apply he
    filter_upwards [Lp.coeFn_sub z y,hz] with ξ h h'
    rw [h,Pi.sub_apply,h']
  have hb : ∀ᵐ ξ, ‖z ξ‖ ≤ ‖x ξ‖ := by
    filter_upwards [hz] with ξ h
    rw [h,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hp ξ)
  have hx : ‖x‖ ≤ W := ((fourierEmbedding m).norm_map g).le.trans hw
  refine ⟨?_,?_,upper_le hs hw hb hd⟩
  · rw [← (fourierEmbedding m).norm_map g',add_mul,one_mul]
    exact (norm_le_norm_add_norm_sub z y).trans
      (add_le_add ((Lp.norm_le_norm_of_ae_le hb).trans hx) hd)
  rw [← (fourierEmbedding m).norm_map (_ - _),map_sub,ha,ha]
  have h₁ := (root_close hs hn hz).trans (mul_le_mul_of_nonneg_left hx hs.le)
  have h₂ : ‖root m z - root m y‖ ≤ s*W := by
    rw [← map_sub]
    exact (root_bound _).trans hd
  rw [mul_assoc,two_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (root m z) _).trans (add_le_add h₁ h₂)

end Rough

end DrumProof.Grid.Frequency
