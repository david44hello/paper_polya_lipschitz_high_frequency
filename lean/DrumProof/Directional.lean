-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.Trials
public import Mathlib.MeasureTheory.Measure.ContinuousPreimage
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof
open MeasureTheory Set Filter
open scoped symmDiff ENNReal InnerProductSpace Topology

variable {d : ℕ} {U : Set (E d)} {k r : ℝ} {e : E d}

theorem Drum.dilate (hU : Drum U) (hr : 0 < r) : Drum (dilateSet r U) := by
  obtain ⟨x,hx⟩ := hU.2.1
  refine ⟨hU.1.preimage (show Continuous (fun y : E d => r⁻¹ • y) by fun_prop),
    ⟨r • x, ?_⟩, ?_⟩
  · change r⁻¹ • r • x ∈ U
    rwa [inv_smul_smul₀ hr.ne']
  · change volume ((fun y : E d => r⁻¹ • y) ⁻¹' U) ≠ ⊤
    rw [Measure.addHaar_preimage_smul volume (inv_ne_zero hr.ne')]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hU.2.2

theorem change_dilate (hr : 0 < r) (U : Set (E d)) (q : E d) :
    change (dilateSet r U) q = r^d * change U (r⁻¹ • q) := by
  have he : dilateSet r U ∆ shift (dilateSet r U) q =
      dilateSet r (U ∆ shift U (r⁻¹ • q)) := by
    rw [shift_preimage,shift_preimage]
    ext x
    simp only [mem_symmDiff, mem_preimage, dilateSet, mem_ofPred_eq, smul_add, smul_neg]
  rw [change, he, vol_dilateSet hr]
  rfl

theorem dilated_transverse_le (hv : volume U ≠ ⊤) (e : E d) (hk : 0 < k) (hr : k ≤ r) :
    transverse (dilateSet r U) e 1 ≤ r ^ d * transverse U e (1/k) := by
  have hr' := hk.trans_le hr
  refine csSup_le ⟨_,0,by simp,by simp,rfl⟩ ?_
  rintro _ ⟨q,hq,hn,rfl⟩
  rw [change_dilate hr']
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_csSup (transverse_bound hv e _) ⟨r⁻¹ • q, by rw [real_inner_smul_left,hq,mul_zero],?_,rfl⟩
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr'),one_div]
  exact (mul_le_of_le_one_right (by positivity) hn).trans (by simpa only [one_div] using one_div_le_one_div_of_le hk hr)

/-- Dilation by a slightly larger frequency converts the closed spectral band into strict trials. -/
theorem trial_above (hd : 1 ≤ d) (hU : Drum U) (hk : 0 < k) (hr : k < r) :
    Trial (dilateSet r U) 1 (count U (k ^ 2)) := by
  have hr' := hk.trans hr
  generalize hcount : count U (k ^ 2) = n
  cases n with
  | zero => exact trial_zero _ _
  | succ m =>
    apply trial_of_eigenvalue hd (hU.dilate hr')
    have h := (le_count_iff_eig_le hd hU.finiteOpen (Nat.succ_pos m)).mp hcount.ge
    change eigenvalue U m ≤ k ^ 2 at h
    rw [eigenvalue_dilateSet hr', zpow_neg, zpow_two, inv_mul_lt_iff₀ (by positivity), mul_one]
    exact h.trans_lt (by rw [sq]; gcongr)

theorem strict_dilated_bound {c C : ℝ} (hd : 1 ≤ d) (hU : Drum U)
    (p : PotentialAt d c C) (hc : 0 < c) (hC : 0 < C)
    (he : ‖e‖ = 1) (hk : 0 < k) (hr : k < r)
    (t : ℝ) (ht : |t| ≤ 1/k) :
    r^d * (c * change U ((r⁻¹ * (k*t)) • e) - C * transverse U e (1/k)) ≤
      weyl d * (r^d * vol U) - (count U (k^2) : ℝ) := by
  have hp := hk.trans hr
  have hF := hU.dilate hp
  have h := p.exhaust hc hC hF.1 hF.2.2 he (trial_above hd hU hk hr)
  rw [vol_dilateSet hp] at h
  have ht' : |k*t| ≤ 1 := by
    rw [abs_mul, abs_of_pos hk, mul_comm]
    exact (le_div_iff₀ hk).mp ht
  have ha : change (dilateSet r U) ((k*t) • e) ≤ axial (dilateSet r U) e 1 :=
    le_csSup (axial_bound hF.2.2 e 1) ⟨k*t,ht',rfl⟩
  rw [change_dilate hp, smul_smul] at ha
  have hw := dilated_transverse_le hU.2.2 e hk hr.le
  linarith only [h,mul_le_mul_of_nonneg_left ha hc.le,mul_le_mul_of_nonneg_left hw hC.le]

theorem closed_direction_bound {c C : ℝ} (hd : 1 ≤ d) (hU : Drum U)
    (p : PotentialAt d c C) (hc : 0 < c) (hC : 0 < C)
    (he : ‖e‖ = 1) (hk : 0 < k) (t : ℝ) (ht : |t| ≤ 1/k) :
    k^d * (c * change U (t • e) - C * transverse U e (1/k)) ≤ deficit U k := by
  have hr : Tendsto (fun r : ℝ => r) (𝓝[>] k) (𝓝 k) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hx := (hr.inv₀ hk.ne' |>.mul_const (k*t)).smul (tendsto_const_nhds (x := e))
  rw [inv_mul_cancel_left₀ hk.ne'] at hx
  have hz := ((change_continuous hU.1 hU.2.2).tendsto _).comp hx
  have h₁ := (hr.pow d).mul ((hz.const_mul c).sub_const (C * transverse U e (1/k)))
  have h₂ := (((hr.pow d).mul_const (vol U)).const_mul (weyl d)).sub_const
    (count U (k^2) : ℝ)
  have hlim := le_of_tendsto_of_tendsto h₁ h₂ (eventually_mem_nhdsWithin.mono
    fun r h => strict_dilated_bound hd hU p hc hC he hk h t ht)
  unfold deficit
  linarith only [hlim]

theorem directional_of_potential {c C : ℝ} (hd : 1 ≤ d) (p : PotentialAt d c C)
    (hc : 0 < c) (hC : 0 < C) : DirectionalAt d c C := by
  intro U ho hv e he k hk
  by_cases h : U.Nonempty
  · have hp : 0 < k^d := pow_pos hk _
    rw [← le_div_iff₀' hp,sub_le_iff_le_add,← le_div_iff₀' hc]
    refine csSup_le ⟨_,0,by rw [abs_zero]; positivity,rfl⟩ ?_
    rintro _ ⟨t,ht,rfl⟩
    rw [le_div_iff₀' hc,← sub_le_iff_le_add,le_div_iff₀' hp]
    exact closed_direction_bound hd ⟨ho,h,hv⟩ p hc hC he hk t ht
  · rw [not_nonempty_iff_eq_empty.mp h]
    have empty (q : E d) : change ∅ q = 0 := by simp [change,shift,vol]
    have ha : axial ∅ e (1/k) = 0 := by
      apply le_antisymm _ (axial_nonneg (by simp) _ (by positivity))
      refine csSup_le ⟨_,0,by rw [abs_zero]; positivity,rfl⟩ ?_
      rintro _ ⟨t,_,rfl⟩
      exact (empty _).le
    have ht : 0 ≤ transverse ∅ e (1/k) := by
      refine le_csSup (transverse_bound (by simp) e _) ⟨0,by simp,by rw [norm_zero]; positivity,?_⟩
      exact (empty _).symm
    simp only [ha, mul_zero, zero_sub, deficit, vol, measure_empty, ENNReal.toReal_zero,
      zero_mul, count, ite_true, Nat.cast_zero, neg_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (neg_nonpos.mpr (by positivity))

/-- Theorem B1.1 from the smooth trial estimate in Theorem B1.2. -/
theorem theorem_B1_1 (hd : 2 ≤ d) (p : Potential d) : Directional d := by
  obtain ⟨c,C,hc,hC,h⟩ := p
  exact ⟨c,C,hc,hC,directional_of_potential (by omega) h hc hC⟩

end DrumProof
