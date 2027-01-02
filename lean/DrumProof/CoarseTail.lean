-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.WindowCore
public import DrumProof.ExteriorIndex
public import DrumProof.LogAllowance
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Phase Projection Module
open scoped ENNReal InnerProductSpace Topology

set_option autoImplicit false

variable {m n : ℕ} {S K : Set (E m)} {δ t C : ℝ}

theorem coarseTube_eq (K : Set (E m)) : tube K 1 = thickening 1 (frontier K) := by
  ext x
  simp [tube, mem_thickening_iff, mem_ball]

/-- The integral constant is independent of the upper limit and the kinetic parameter. -/
def coarseMoment (n : ℕ) := ∫ s in Ioc (0:ℝ) 1, rankCost n (s * (1/160))

theorem coarseMoment_nonneg (n : ℕ) : 0 ≤ coarseMoment n :=
  integral_nonneg fun _ => pow_nonneg (by positivity) _

theorem coarseLog_integral (n : ℕ) (ht : 0 < t) (hd : 0 < δ) :
    (∫ s in Ioc (0:ℝ) t, rankCost n (s * (δ/160))) ≤
      t * rankCost n (t*δ) * coarseMoment n := by
  have h := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
    (fun s => rankCost n (s * (δ/160))) t
  rw [smul_eq_mul,mul_zero,mul_one,intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le ht.le] at h
  rw [← h,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ht.le
  unfold coarseMoment
  rw [← integral_const_mul]
  have hi : IntegrableOn (fun s => rankCost n (t*s*(δ/160))) (Ioc 0 1) := by
    simpa only [mul_left_comm t, mul_assoc] using
      rank_integrable n (show 0 < t*(δ/160) by positivity)
  refine setIntegral_mono_on hi ((rank_integrable n (show (0:ℝ) < 1/160 by norm_num)).const_mul _)
    measurableSet_Ioc ?_
  intro s hs
  have hs' := hs.1
  unfold rankCost
  rw [← mul_pow,show t*s*(δ/160) = (t*δ)*(s*(1/160)) by ring,
    log_mul (by positivity) (by positivity)]
  apply pow_le_pow_left₀ (by positivity)
  linarith only [abs_add_le (log (t*δ)) (log (s*(1/160))),
    mul_nonneg (abs_nonneg (log (t*δ))) (abs_nonneg (log (s*(1/160))))]

private theorem coarse_integrate {d b : ℝ → ℝ}
    (ht : 0 < t) (ht' : t ≤ 1) (hd : 0 < δ) (hi : IntegrableOn d (Ioi 0))
    (hb : Integrable b) (hn : 0 ≤ b) {a c : ℝ} (hc : 0 ≤ c)
    (h : ∀ s ∈ Ioc (0:ℝ) t, d s ≤ a + c * rankCost n (s * (δ/160)) + b s) :
    (∫ s in Ioo (0:ℝ) t, d s) ≤
      t*a + c * (t * rankCost n (t*δ) * coarseMoment n) + ∫ s, b s := by
  have hi' : IntegrableOn d (Ioc 0 t) := hi.mono_set Ioc_subset_Ioi_self
  have ha : IntegrableOn (fun _ => a) (Ioc (0:ℝ) t) := integrableOn_const (by simp)
  have hj : IntegrableOn (fun s => c * rankCost n (s * (δ/160))) (Ioc 0 t) := by
    exact ((rank_integrable n (show 0 < δ/160 by positivity)).mono_set
      (Ioc_subset_Ioc_right ht')).const_mul c
  have haj : IntegrableOn (fun s => a + c * rankCost n (s * (δ/160))) (Ioc 0 t) :=
    ha.add hj
  have hall : IntegrableOn (fun s => a + c * rankCost n (s * (δ/160)) + b s) (Ioc 0 t) :=
    haj.add hb.integrableOn
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  apply (setIntegral_mono_on hi' hall measurableSet_Ioc h).trans
  rw [integral_add haj hb.integrableOn,integral_add ha hj,setIntegral_const,
    volume_real_Ioc_of_le ht.le,sub_zero,smul_eq_mul,integral_const_mul]
  exact add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (coarseLog_integral n ht hd) hc))
    (setIntegral_le_integral hb (Eventually.of_forall hn))

/-- Integrate the three rank costs up to t. The term from the exterior of the
discarded set uses its full trace, while the two other terms use the short interval. -/
theorem coarseTail_of_exterior [NeZero m] (hK : MeasurableSet K) (hS : MeasurableSet S)
    (hk : K ⊆ S) (hf : volume S ≠ ⊤) (ht : 0 < t) (ht' : t ≤ 1)
    (hd : 0 < δ) (hd' : δ ≤ 1/2) (hc : 0 ≤ C)
    (he : ExteriorApprox hK C (vol (tube K 1))) :
    (∫ s in Ioo (0:ℝ) t, (shifted (core hS) (sectionForm δ (S \ K)) (rawOperator hS) s : ℝ)) ≤
      t * (lowCost m * vol (S \ K)) +
      C * vol (tube K 1) * (t * rankCost (m+3) (t*δ) * coarseMoment (m+3)) +
      (72/δ)*(π*weyl (m+1)*vol (S \ K)) := by
  let A := S \ K
  have hA : MeasurableSet A := hS.diff hK
  have ha : volume A ≠ ⊤ := measure_ne_top_of_subset sdiff_subset hf
  obtain ⟨b,hb,hj,hb',hn⟩ := outside_conditions hS hA ha hd
  obtain ⟨k,hk',D,hD⟩ := deletion_conditions hS hf hA ha Subset.rfl hd (by linarith)
  have hdel (v) (hv : v ∈ core hS) (hv' : D v = 0) :
      δ*‖(extraMap hS hA v).val‖^2 ≤ 9*control δ A v^2 := by
    rw [extra_eq]
    have h := pow_le_pow_left₀ (norm_nonneg _) (hD v hv hv') 2
    rw [mul_pow,div_pow,sq_sqrt hd.le,div_mul_eq_mul_div,le_div_iff₀ hd] at h
    linarith only [h]
  rw [← hb']
  refine coarse_integrate ht ht' hd (index_integrable hS hf hd.le hd' A) hj hb
    (mul_nonneg hc (vol_nonneg _)) ?_
  intro s hs
  have hs' := hs.1
  have hs1 := hs.2.trans ht'
  obtain ⟨l,hl,L,hL⟩ := he (s*(δ/160)) (by positivity)
    (by linarith only [mul_le_mul_of_nonneg_right hs1 hd.le,hd'])
  obtain ⟨n,hn',N,hN⟩ := hn s hs'
  have hp (v) (hv : v ∈ core hS) (h : (L.comp (extraMap hS hK)) v = 0)
      (h₀ : δ*‖(extraMap hS hA v).val‖^2 ≤ 9*control δ A v^2) :
      8*‖outside hS (v.val - (extraMap hS hA v).val)‖^2 ≤ s*control δ A v^2 := by
    rw [← split_core hS hK]
    have hh := (outside_mono hS hK hk _).trans (hL (extraMap hS hK v) h)
    linarith only [hh,mul_le_mul_of_nonneg_left
      (cap_core hS hK hf A hd (by linarith) hv h₀) hs'.le]
  have hx := shifted_cap hS hA A hf hd hd' hs' hs1 D (L.comp (extraMap hS hK)) N hdel hp hN
  have h' := Nat.cast_le (α := ℝ) |>.mpr hx
  rw [Nat.cast_add,Nat.cast_add] at h'
  exact h'.trans (add_le_add (add_le_add hk' hl) hn'.ge)

theorem coarseTail_rate (n : ℕ) :
    Tendsto (fun t : ℝ => t * (1 + |log t|)^n) (𝓝[>] 0) (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (Barrier.logCost_small n)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_nonneg (le_of_lt ht) (by positivity)
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by linarith [abs_nonneg (log t)] :
      1 + |log t| ≤ 1 + 8 * |log t|) _) (le_of_lt ht)

private theorem quarter_log (n : ℕ) {t : ℝ} (ht : 0 < t) :
    rankCost n (t*(1/4)) ≤ rankCost n t * rankCost n (1/4) := by
  unfold rankCost
  rw [← mul_pow,log_mul ht.ne' (by norm_num)]
  apply pow_le_pow_left₀ (by positivity)
  linarith only [abs_add_le (log t) (log (1/4)),
    mul_nonneg (abs_nonneg (log t)) (abs_nonneg (log (1/4)))]

private theorem coarse_absorb (m : ℕ) {p a : ℝ} (hp : 0 ≤ p) (ha : 0 ≤ a)
    (hc : 0 ≤ C) (ht : 0 < t) (ht' : t ≤ 1) :
    t * (lowCost m * a) +
      C * p * (t * rankCost (m+3) (t*(1/4)) * coarseMoment (m+3)) +
      (72/(1/4))*(π*weyl (m+1)*a) ≤
      (C * rankCost (m+3) (1/4) * coarseMoment (m+3) +
        |lowCost m| + 288 * (π*weyl (m+1))) * (t * rankCost (m+3) t * p + a) := by
  have hw := weyl_pos (m+1)
  have hm := coarseMoment_nonneg (m+3)
  have hr : 0 ≤ rankCost (m+3) t := by unfold rankCost; positivity
  have hq : 0 ≤ rankCost (m+3) (1/4) := by unfold rankCost; positivity
  have h₁ : t * (lowCost m * a) ≤ |lowCost m| * a :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self _) ha) ht.le).trans
      (mul_le_of_le_one_left (by positivity) ht')
  have h₂ := mul_le_mul_of_nonneg_left (quarter_log (m+3) ht)
    (show 0 ≤ C*p*t*coarseMoment (m+3) by positivity)
  linarith only [h₁,h₂,
    show 0 ≤ C * rankCost (m+3) (1/4) * coarseMoment (m+3) * a by positivity,
    show 0 ≤ (|lowCost m| + 288 * (π*weyl (m+1))) * (t * rankCost (m+3) t * p) by positivity]

/-- A dimension-only constant for the short raw-metric integral. The price per unit
of discarded volume remains bounded as the upper threshold tends to zero. -/
theorem coarseTail (m : ℕ) [NeZero m] :
    ∃ C : ℝ, 0 < C ∧ ∀ {K S : Set (E m)} (_hK : MeasurableSet K) (hS : MeasurableSet S),
      K ⊆ S → volume S ≠ ⊤ → volume (thickening 1 (frontier K)) ≠ ⊤ →
      ∀ {t : ℝ}, 0 < t → t ≤ 1 →
      (∫ s in Ioo (0:ℝ) t, (shifted (core hS) (sectionForm (1/4) (S \ K))
        (rawOperator hS) s : ℝ)) ≤
        C * (t * (1+|log t|)^(m+3) * vol (thickening 1 (frontier K)) + vol (S \ K)) := by
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  obtain ⟨B,L,hb,hl,hu⟩ := uniform_local m hm
  let D := 1400000*B + tubeCost m L
  have hw := weyl_pos (m+1)
  have hd : 0 ≤ D := by
    have := pack_pos m
    unfold D tubeCost nearConstant
    positivity
  refine ⟨D * rankCost (m+3) (1/4) * coarseMoment (m+3) +
      |lowCost m| + 288 * (π*weyl (m+1)),?_,?_⟩
  · have := coarseMoment_nonneg (m+3)
    unfold rankCost
    positivity
  intro K S hK hS hk hf htube t ht ht'
  rw [← coarseTube_eq] at htube ⊢
  have he : ExteriorApprox hK D (vol (tube K 1)) :=
    exterior_of_far hK hm htube le_rfl hl hb (far_poles hK (measure_ne_top_of_subset hk hf)
      (far_of_local hK (hu hK htube le_rfl)))
  exact (coarseTail_of_exterior hK hS hk hf ht ht' (by norm_num : (0:ℝ) < 1/4)
    (by norm_num) hd he).trans (coarse_absorb m (vol_nonneg _) (vol_nonneg _) hd ht ht')

/-- Transfer to a smaller form or a smaller domain. The first two conclusions
supply the raw-index hypotheses of the localization estimate. -/
theorem coarseTail_compare (hS : MeasurableSet S) (hf : volume S ≠ ⊤)
    {domain : Submodule ℝ (sectionSpace hS)} (hd : domain ≤ core hS)
    {L : sectionSpace hS → ℝ} (hl : ∀ v ∈ domain, L v ≤ sectionForm (1/4) (S \ K) v)
    (t : ℝ) :
    (∀ s : ℝ, 0 < s → ∃ d, IndexLE domain L (rawOperator hS) s d) ∧
    IntegrableOn (fun s => (shifted domain L (rawOperator hS) s : ℝ)) (Ioo 0 t) ∧
    (∫ s in Ioo (0:ℝ) t, (shifted domain L (rawOperator hS) s : ℝ)) ≤
      ∫ s in Ioo (0:ℝ) t, (shifted (core hS) (sectionForm (1/4) (S \ K))
        (rawOperator hS) s : ℝ) := by
  let d := shifted (core hS) (sectionForm (1/4) (S \ K)) (rawOperator hS)
  let u := shifted domain L (rawOperator hS)
  have he : ExactIndex (core hS) (sectionForm (1/4) (S \ K)) (rawOperator hS) d :=
    exact_shifted (fun _ hs => ⟨_,index_finite hS hf (by norm_num) (by norm_num) _ hs⟩)
  have h (s : ℝ) (hs : 0 < s) : IndexLE domain L (rawOperator hS) s (d s) := by
    intro V hV hv hp
    apply (he s hs _).mpr le_rfl V hV (hv.trans hd)
    exact fun v hmem hn => (hp v hmem hn).trans_le (hl v (hv hmem))
  have hfin : ∀ s : ℝ, 0 < s → ∃ n, IndexLE domain L (rawOperator hS) s n :=
    fun s hs => ⟨_,h s hs⟩
  have hu := exact_shifted hfin
  have hle (s : ℝ) (hs : 0 < s) : (u s : ℝ) ≤ d s :=
    Nat.cast_le.mpr ((hu s hs _).mp (h s hs))
  have hi : IntegrableOn (fun s => (d s : ℝ)) (Ioi 0) :=
    index_integrable hS hf (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num) _
  have hm : AEMeasurable (fun s => (u s : ℝ)) (volume.restrict (Ioi 0)) := by
    apply aemeasurable_restrict_of_measurable_subtype measurableSet_Ioi
    exact (show Antitone (fun x : Ioi (0:ℝ) => (u x : ℝ)) from
      fun x y hxy => Nat.cast_le.mpr (hu.mono raw_positive x.property y.property hxy)).measurable
  have hj : IntegrableOn (fun s => (u s : ℝ)) (Ioi 0) :=
    hi.mono_nonneg hm.aestronglyMeasurable (Eventually.of_forall fun _ => Nat.cast_nonneg _)
      (ae_restrict_of_forall_mem measurableSet_Ioi hle)
  have hj' := hj.mono_set (show Ioo 0 t ⊆ Ioi 0 from Ioo_subset_Ioi_self)
  exact ⟨hfin,hj',setIntegral_mono_on hj' (hi.mono_set Ioo_subset_Ioi_self)
    measurableSet_Ioo fun s hs => hle s hs.1⟩

end DrumProof.Grid.Frequency
