-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.SlabShape
public import DrumProof.SmallVolumeGap
public import DrumProof.TubeBuffer
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.LongSlab
open Set MeasureTheory Real Filter Metric Module
open Grid Grid.Frequency Barrier
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

variable {m : ℕ} {K D : Set (E m)} {hD : MeasurableSet D} {η : ℝ}

def densityRate (m : ℕ) := exp 2 * nashBudget m

theorem densityRate_pos (m : ℕ) : 0 < densityRate m :=
  mul_pos (exp_pos _) (nashBudget_pos _)

theorem half_upper (hm : 1 ≤ m) (hD' : Body D) (w : WallSpectrum hD 0) :
    half w.modes.v ≤ halfMean D 1 := by
  obtain ⟨hi,he⟩ := integrate_strict_modes w.modes.v
  obtain ⟨hc,hw⟩ := Slice.integrate_count hm hD'.drum 1
  rw [one_pow] at hc hw
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  rw [← he,← hw]
  apply integral_mono hi hc
  intro t
  apply Nat.cast_le.mpr
  by_cases h : 0 ≤ 1-t^2
  · exact modes_count_le hm hD'.1 hD'.drum.2.2 w h (sub_le_self _ (sq_nonneg _))
  have hh (i) : ¬ w.modes.v i < 1-t^2 :=
    not_lt.mpr ((not_le.mp h).le.trans (w.modes.pos i))
  simp [hh]

theorem half_crude (hm : 1 ≤ m) (hf : volume D ≠ ⊤) (w : WallSpectrum hD 0) :
    half w.modes.v ≤ densityRate m * vol D := by
  have hi (i) : IntegrableOn (fun y => ((w.e i).val y)^2) D :=
    (Lp.memLp _).integrable_sq.integrableOn
  have hv (i) : (∫ y in D, ((w.e i).val y)^2) = 1 := by
    have hh : mask hD (w.e i).val = (w.e i).val := by
      apply Lp.ext
      filter_upwards [mask_ae hD (w.e i).val,section_support hD (w.e i)] with y hy he
      rw [hy]
      by_cases h : y ∈ D
      · rw [indicator_of_mem h]
      rw [indicator_of_notMem h,he h]
    have he := mask_sq hD (w.e i).val
    simp only [hh,Real.norm_eq_abs,sq_abs] at he
    rw [← he]
    change ‖w.J (w.modes.z i)‖^2 = 1
    rw [w.modes.ortho.norm_eq_one,one_pow]
  have hd := wall_density hm hf w
  unfold half
  calc
    _ ≤ ∑ i, ∫ y in D, ((w.e i).val y)^2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [hv]
      exact sqrt_le_one.mpr (max_le (sub_le_self _ (w.modes.pos i)) zero_le_one)
    _ = ∫ y in D, ∑ i, ((w.e i).val y)^2 := (integral_finsetSum _ (fun i _ => hi i)).symm
    _ ≤ ∫ _ in D, densityRate m := integral_mono_ae (integrable_finsetSum _ fun i _ => hi i)
      (integrableOn_const hf) (ae_restrict_of_ae hd)
    _ = _ := by rw [setIntegral_const,smul_eq_mul,mul_comm]; rfl

theorem body_buffer (hk : Body K) (hη : 0 < η) : Body (thickening η K) :=
  ⟨isOpen_thickening,hk.2.1.mono (self_subset_thickening hη K),
    hk.2.2.1.thickening,hk.2.2.2.thickening η⟩

theorem radius_mono (hm : 1 ≤ m) (hD : Body D) (h : K ⊆ D) :
    inradius K ≤ inradius D := by
  let _ : NeZero m := ⟨by omega⟩
  have hne : {r : ℝ | 0 ≤ r ∧ ∃ y, ball y r ⊆ K}.Nonempty :=
    ⟨0,le_rfl,0,by simp⟩
  apply csSup_le hne
  rintro r ⟨hr,x,hx⟩
  refine le_csSup ?_ ⟨hr,x,hx.trans h⟩
  refine ⟨diam D,?_⟩
  rintro s ⟨hs,y,hys⟩
  have hle := diam_mono hys hD.2.2.1
  rw [diam_ball_eq y hs] at hle
  linarith only [hle,hs]

/-- For small sections the crude bound costs at most a multiple of
their perimeter, with a constant depending on the threshold T. -/
theorem half_section {b T : ℝ} (hm : 1 ≤ m) (hb : 0 < b) (hT : 1 ≤ T)
    (hl : LayerBound m) (hmono : SurfaceMono m)
    (h : ∀ S : Set (E m), Body S → T ≤ inradius S →
      halfMean S 1 ≤ π * weyl (m+1) * vol S - b * surface S)
    (hK : Body K) (hη : 0 < η) {hD : MeasurableSet (thickening η K)}
    (w : WallSpectrum hD 0) {E : Prop} [Decidable E] (hend : ¬ E → T ≤ inradius K) :
    half w.modes.v ≤ π*weyl (m+1)*vol K - b*surface K +
      (π*weyl (m+1)+densityRate m)*vol (thickening η K \ K) +
      if E then (densityRate m*T+b)*surface K else 0 := by
  let D := thickening η K
  have hd : Body D := body_buffer hK hη
  have hsub : K ⊆ D := self_subset_thickening hη _
  have hvol : vol D = vol K + vol (D \ K) := by
    have hdv : vol (D \ K) = vol D - vol K := measureReal_sdiff hsub hK.1.measurableSet hd.drum.2.2
    linarith only [hdv]
  have he := densityRate_pos m
  have hw := mul_pos pi_pos (weyl_pos (m+1))
  have hp := surface_nonneg K
  have h₀ : 0 ≤ densityRate m*T+b := add_nonneg
    (mul_nonneg he.le (zero_le_one.trans hT)) hb.le
  by_cases hgood : T ≤ inradius K
  · have hh := (half_upper hm hd w).trans (h D hd (hgood.trans (radius_mono hm hd hsub)))
    have hc : 0 ≤ if E then (densityRate m*T+b)*surface K else 0 := by split <;> positivity
    rw [hvol] at hh
    linarith only [hh,hc,mul_nonneg he.le (vol_nonneg (D \ K)),
      mul_le_mul_of_nonneg_left (hmono K D hK hd hsub) hb.le]
  have he' := of_not_not (fun h => hgood (hend h))
  rw [ite_eq_left he']
  have hh := half_crude hm hd.drum.2.2 w
  rw [hvol] at hh
  have hx := (hl K hK).trans (mul_le_mul_of_nonneg_right (not_le.mp hgood).le hp)
  linarith only [hh,mul_nonneg hw.le (vol_nonneg K),mul_nonneg hw.le (vol_nonneg (D \ K)),
    mul_le_mul_of_nonneg_left hx he.le]

/-- Select the two small scales after the coefficient of the rank cost.
This leaves the length of a slab free to increase later. -/
theorem price_scales (m : ℕ) {A C B δ : ℝ}
    (hA : 0 < A) (hC : 0 < C) (hB : 0 < B) (hδ : 0 < δ) :
    ∃ t η : ℝ, 0 < t ∧ t ≤ 1/250 ∧ 0 < η ∧ η < 1 ∧
      2*A*(t*logCost (m+3) t)*C*B +
        (π*weyl (m+1)+densityRate m + bufferRate t*densityRate m)*B*η ≤ δ := by
  have hh := (logCost_small (m+3)).eventually_lt_const
    (show 0 < δ/2/(2*A*C*B) by positivity)
  obtain ⟨t,ht,hq⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioc 0 (1/250) from
    Ioc_mem_nhdsGT (by norm_num)).and hh).exists
  let X := (π*weyl (m+1)+densityRate m + bufferRate t*densityRate m)*B
  have hX : 0 < X := by
    have := ht.1
    have := densityRate_pos m
    have := weyl_pos (m+1)
    unfold X bufferRate
    positivity
  obtain ⟨η,hη,hy⟩ := exists_between (lt_min zero_lt_one (show 0 < δ/2/X by positivity))
  refine ⟨t,η,ht.1,ht.2,hη,hy.trans_le (min_le_left _ _),?_⟩
  have h₁ := (lt_div_iff₀' (by positivity : 0 < 2*A*C*B)).mp hq
  have h₂ := (lt_div_iff₀' hX).mp (hy.trans_le (min_le_right _ _))
  change 2*A*(t*logCost (m+3) t)*C*B + X*η ≤ δ
  linarith only [h₁,h₂]

end DrumProof.LongSlab
