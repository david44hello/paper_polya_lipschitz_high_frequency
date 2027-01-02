-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.ModesCount
public import DrumProof.Gaps
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter
open scoped ENNReal

/- Each strict layer is an open interval, empty for modes at or above one. -/
theorem integrate_strict_modes {n : ℕ} (v : Fin n → ℝ) :
    Integrable (fun t : ℝ => ((Finset.univ.filter fun i => v i < 1-t^2).card : ℝ)) ∧
    (∫ t : ℝ, ((Finset.univ.filter fun i => v i < 1-t^2).card : ℝ)) =
      2 * Barrier.half v := by
  let r (i) := √(Barrier.mass (v i))
  let I (i) := Ioo (-r i) (r i)
  have hmem (i) (t : ℝ) : t ∈ I i ↔ v i < 1-t^2 := by
    unfold I r
    rw [mem_Ioo,← abs_lt,Real.lt_sqrt (abs_nonneg _),sq_abs,Barrier.mass,
      lt_max_iff,or_iff_left (not_lt.mpr (sq_nonneg t)),lt_sub_comm]
  have hi (i) : Integrable ((I i).indicator (1 : ℝ → ℝ)) :=
    (integrableOn_const (C := (1:ℝ)) (by simp [I])).integrable_indicator measurableSet_Ioo
  have he (t : ℝ) : ((Finset.univ.filter fun i => v i < 1-t^2).card : ℝ) =
      ∑ i, (I i).indicator 1 t := by
    simp only [Finset.natCast_card_filter,indicator,hmem,Pi.one_apply]
  simp_rw [he]
  refine ⟨integrable_finsetSum _ (fun i _ => hi i),?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i),Barrier.half,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_indicator_one measurableSet_Ioo,
    Real.volume_real_Ioo_of_le (neg_le_self (sqrt_nonneg _))]
  ring

/- The free density takes arbitrarily small positive values between zero
and one. The preimage of the range below the counting threshold is open. -/
private theorem small_weyl_mass {W : ℝ → ℝ} (hc : Continuous W) (hi : Integrable W)
    (hn : 0 ≤ W) (h0 : 0 < W 0) (h1 : W 1 = 0) {V : ℝ} (hV : 0 < V) :
    0 < ∫ t in W ⁻¹' Ioo 0 (1/V), W t := by
  obtain ⟨x,hx,hx'⟩ := exists_between (lt_min h0 (show 0 < 1/V by positivity))
  obtain ⟨hx₀,hxV⟩ := lt_min_iff.mp hx'
  obtain ⟨t,_,ht⟩ := intermediate_value_Icc' zero_le_one hc.continuousOn
    (show x ∈ Icc (W 1) (W 0) from ⟨h1.trans_le hx.le,hx₀.le⟩)
  have hs : (W ⁻¹' Ioo 0 (1/V)).Nonempty := ⟨t,by rw [mem_preimage,ht]; exact ⟨hx,hxV⟩⟩
  apply (setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall hn) hi.integrableOn).mpr
  refine ((isOpen_Ioo.preimage hc).measure_pos volume hs).trans_le (measure_mono ?_)
  intro u hu
  exact ⟨hu.1.ne',hu⟩

/-- The non-strict count gives a uniform gain per unit volume in the half
Riesz mean on all sections of volume at most V, including empty sections. -/
theorem volume_half_gap (m : ℕ) (hm : 1 ≤ m) (V : ℝ) (hV : 0 < V) :
    ∃ a : ℝ, 0 < a ∧ a ≤ π * weyl (m+1) ∧
      ∀ {D : Set (E m)} {hD : MeasurableSet D}, IsOpen D → volume D ≠ ⊤ →
        Slice.NonStrict D → ∀ (w : WallSpectrum hD 0),
          Barrier.half w.modes.v ≤ (π * weyl (m+1) - if vol D ≤ V then a else 0) * vol D := by
  let W (t : ℝ) := weyl m * √(1-t^2)^m
  have hc : Continuous W := by unfold W; fun_prop
  have hw : 0 ≤ W := fun t => mul_nonneg (weyl_pos m).le (pow_nonneg (sqrt_nonneg _) _)
  have h0 : 0 < W 0 := by simpa [W] using weyl_pos m
  have h1 : W 1 = 0 := by simp [W,zero_pow (show m ≠ 0 by omega)]
  obtain ⟨hi,he⟩ := Slice.integrate_weyl hm (k := 1) zero_lt_one
  simp only [one_pow,mul_one] at hi he
  change Integrable W at hi
  change (∫ t, W t) = 2 * π * weyl (m+1) at he
  let S := W ⁻¹' Ioo 0 (1/V)
  let a := (∫ t in S, W t)/2
  have ha : 0 < a := half_pos (small_weyl_mass hc hi hw h0 h1 hV)
  have ha' : a ≤ π * weyl (m+1) := by
    have h := setIntegral_le_integral (s := S) hi (Eventually.of_forall hw)
    unfold a
    linarith only [h,he]
  refine ⟨a,ha,ha',?_⟩
  intro D hD ho hf hs w
  let N (t : ℝ) : ℝ := (Finset.univ.filter fun i => w.modes.v i < 1-t^2).card
  obtain ⟨hn,hen⟩ := integrate_strict_modes w.modes.v
  change Integrable N at hn
  change (∫ t, N t) = 2 * Barrier.half w.modes.v at hen
  have hb (t : ℝ) : N t ≤ W t * vol D := by
    by_cases hp : 0 < 1-t^2
    · have h := hs _ (sqrt_pos.mpr hp)
      rw [sq_sqrt hp.le] at h
      exact (Nat.cast_le.mpr (modes_count_le hm ho hf w hp.le
        (sub_le_self _ (sq_nonneg t)))).trans (h.trans_eq (mul_right_comm _ _ _))
    have hz (i) : ¬ w.modes.v i < 1-t^2 :=
      not_lt.mpr ((not_lt.mp hp).trans (w.modes.pos i))
    rw [show N t = 0 by simp [N,hz]]
    exact mul_nonneg (hw t) (vol_nonneg D)
  have hd : Integrable (fun t => W t * vol D - N t) := (hi.mul_const _).sub hn
  have hd₀ (t) : 0 ≤ W t * vol D - N t := sub_nonneg.mpr (hb t)
  have hgap : 2 * (if vol D ≤ V then a else 0) * vol D ≤ ∫ t, W t * vol D - N t := by
    split_ifs with h
    · rw [show 2 * a = ∫ t in S, W t by unfold a; ring,← integral_mul_const]
      refine le_trans ?_ (setIntegral_le_integral (s := S) hd (Eventually.of_forall hd₀))
      apply le_of_eq
      apply setIntegral_congr_fun (isOpen_Ioo.preimage hc).measurableSet
      intro t ht
      have hlt : N t < 1 := (hb t).trans_lt
        ((mul_le_mul_of_nonneg_left h (hw t)).trans_lt ((lt_div_iff₀ hV).mp ht.2))
      have hz : N t = 0 := Nat.cast_eq_zero.mpr (Nat.cast_lt_one.mp hlt)
      simp only [hz,sub_zero]
    rw [mul_zero,zero_mul]
    exact integral_nonneg hd₀
  rw [integral_sub (hi.mul_const _) hn,integral_mul_const,he,hen] at hgap
  linarith only [hgap]

end DrumProof.Grid.Frequency
