-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.Dilation
public import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace Variation
open Classical
abbrev Euc := E
variable {d : ℕ} {U V : Set (E d)}
variable {f g : Euc d → ℝ}

def Test (f : Euc d → ℝ) : Prop := ContDiff ℝ 1 f ∧ HasCompactSupport f

theorem Test.diff (hf : Test f) : Differentiable ℝ f := hf.1.differentiable one_ne_zero

theorem Test.int (hf : Test f) : Integrable f :=
  hf.1.continuous.integrable_of_hasCompactSupport hf.2

theorem Test.sub (hf : Test f) (hg : Test g) : Test (f - g) :=
  ⟨hf.1.sub hg.1, hf.2.sub hg.2⟩

theorem Test.add (hf : Test f) (hg : Test g) : Test (f + g) :=
  ⟨hf.1.add hg.1, hf.2.add hg.2⟩

theorem compact_sum {E : Type*} [AddCommGroup E] {ι : Type*}
    (s : Finset ι) {v : ι → Euc d → E} (hv : ∀ i ∈ s, HasCompactSupport (v i)) :
    HasCompactSupport (fun x => ∑ i ∈ s, v i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using! (HasCompactSupport.zero : HasCompactSupport (0 : Euc d → E))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hv _ (Finset.mem_insert_self ..)).add (ih fun j hj => hv j (Finset.mem_insert_of_mem hj))

theorem Test.sum {ι : Type*} (s : Finset ι) {v : ι → Euc d → ℝ} (hv : ∀ i ∈ s, Test (v i)) :
    Test (fun x => ∑ i ∈ s, v i x) :=
  ⟨ContDiff.sum (fun i hi => (hv i hi).1), compact_sum s fun i hi => (hv i hi).2⟩

theorem basis_decomp (z : Euc d) :
    (∑ i : Fin d, z i • EuclideanSpace.single i (1 : ℝ)) = z := by
  simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
    (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr z

structure Weights (s : Finset (Euc d)) (p : Euc d → Euc d → ℝ) : Prop where
  test : ∀ i ∈ s, Test (p i)
  nonneg : ∀ i ∈ s, ∀ x, 0 ≤ p i x
  total : ∀ x, ∑ i ∈ s, p i x ≤ 1

private theorem weights_of_bumps (b : ∀ i : Euc d, ContDiffBump i) (s : Finset (Euc d)) :
    ∃ p, Weights s p ∧
      (∀ x, (∃ i ∈ s, b i x = 1) → ∑ i ∈ s, p i x = 1) ∧
      ∀ i ∈ s, ∀ x, b i x = 0 → p i x = 0 := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ _ => 0, ⟨?_, ?_, ?_⟩, ?_, ?_⟩ <;> simp
  | @insert i s hi ih =>
    obtain ⟨p, hp, h1, h0⟩ := ih
    let q (j x : Euc d) : ℝ := if j = i then b i x else (1 - b i x) * p j x
    have hqi : q i = (b i : Euc d → ℝ) := by funext; simp [q]
    have hqj (j) (hj : j ∈ s) : q j = fun x => (1 - b i x) * p j x := by
      have hn : j ≠ i := by rintro rfl; contradiction
      simp only [q, ite_eq_right hn]
    have he (x) : ∑ j ∈ insert i s, q j x = b i x + (1 - b i x) * ∑ j ∈ s, p j x := by
      rw [Finset.sum_insert hi, hqi, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun j hj => by rw [hqj j hj]
    have hc : Test (b i : Euc d → ℝ) := ⟨(b i).contDiff (n := 1), (b i).hasCompactSupport⟩
    refine ⟨q, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rwa [hqi]
      rw [hqj j hj]
      exact ⟨(contDiff_const.sub hc.1).mul (hp.test j hj).1,
        (hp.test j hj).2.mul_left (f := fun x => 1 - b i x)⟩
    · intro j hj x
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [hqi]
        exact (b _).nonneg
      rw [hqj j hj]
      exact mul_nonneg (sub_nonneg.mpr (b i).le_one) (hp.nonneg j hj x)
    · intro x
      rw [he]
      linarith [mul_le_of_le_one_right (sub_nonneg.mpr ((b i).le_one (x := x))) (hp.total x)]
    · rintro x ⟨j, hj, hjx⟩
      rw [he]
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simp [hjx]
      rw [h1 x ⟨j, hj, hjx⟩]
      ring
    · intro j hj x hx
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rwa [hqi]
      simp [hqj j hj, h0 j hj x hx]

theorem weights_cover {K : Set (Euc d)} (hK : IsCompact K) (O : Euc d → Set (Euc d))
    (ho : ∀ x ∈ K, O x ∈ 𝓝 x) :
    ∃ s : Finset (Euc d), ∃ p, Weights s p ∧
      (∀ x ∈ K, ∑ i ∈ s, p i x = 1) ∧ ∀ i ∈ s, ∀ x, p i x ≠ 0 → x ∈ O i := by
  have hr (x : Euc d) : ∃ r : ℝ, 0 < r ∧ (x ∈ K → Metric.ball x r ⊆ O x) := by
    by_cases hx : x ∈ K
    · obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp (ho x hx)
      exact ⟨r, hr, fun _ => h⟩
    exact ⟨1, one_pos, fun h => (hx h).elim⟩
  choose r hr hrO using hr
  let b : ∀ i : Euc d, ContDiffBump i := fun i =>
    ⟨r i / 2, r i, half_pos (hr i), half_lt_self (hr i)⟩
  obtain ⟨a, ha, hf, hc⟩ := hK.elim_finite_subcover_image
    (b := K) (c := fun i => Metric.ball i (r i / 2))
    (fun _ _ => Metric.isOpen_ball) (fun x hx =>
      mem_iUnion₂.mpr ⟨x, hx, Metric.mem_ball_self (half_pos (hr x))⟩)
  obtain ⟨p, hp, h1, h0⟩ := weights_of_bumps b hf.toFinset
  refine ⟨_, p, hp, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi, hix⟩ := mem_iUnion₂.mp (hc hx)
    exact h1 x ⟨i, hf.mem_toFinset.mpr hi, (b i).one_of_mem_closedBall
      (Metric.ball_subset_closedBall hix)⟩
  · intro i hi x hx
    apply hrO i (ha (hf.mem_toFinset.mp hi))
    by_contra hn
    exact hx (h0 i hi x ((b i).zero_of_le_dist (le_of_not_gt hn)))

theorem cutoff {K : Set (Euc d)} (hK : IsCompact K) (hU : IsOpen U) (hku : K ⊆ U) :
    ∃ f : Euc d → ℝ, Test f ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
      (∀ x ∈ K, f x = 1) ∧ ∀ x ∉ U, f x = 0 := by
  obtain ⟨s, p, hp, h1, h0⟩ := weights_cover hK (fun _ => U)
    (fun _ hx => hU.mem_nhds (hku hx))
  exact ⟨_, Test.sum s hp.test, fun x => ⟨Finset.sum_nonneg (fun i hi => hp.nonneg i hi x),
    hp.total x⟩, h1, fun x hx => Finset.sum_eq_zero fun i hi => by
      by_contra hn
      exact hx (h0 i hi x hn)⟩
abbrev Probe (d : ℕ) := {f : Euc d → ℝ // Test f ∧ ∀ x, |f x| ≤ 1}
theorem translate_open (hU : IsOpen U) (q : Euc d) : IsOpen (translateSet U q) :=
  hU.preimage (continuous_id.sub (continuous_const (y := q)))

theorem translate_finite (hU : IsFiniteVolOpen U) (q : Euc d) :
    IsFiniteVolOpen (translateSet U q) := by
  have h := hU.vol_pos
  rw [← vol_translateSet U q] at h
  exact ⟨translate_open hU.1 q, ENNReal.toReal_pos_iff.mp h⟩

def shiftGap (U : Set (Euc d)) (q : Euc d) : ℝ :=
  vol ((U \ translateSet U q) ∪ (translateSet U q \ U))
private theorem sdiff_finite (hU : IsFiniteVolOpen U) (V : Set (Euc d)) :
    volume (U \ V) ≠ ⊤ :=
  (lt_of_le_of_lt (measure_mono Set.sdiff_subset) hU.2.2).ne

theorem shiftGap_eq (hU : IsFiniteVolOpen U) (q : Euc d) :
    shiftGap U q = vol (U \ translateSet U q) + vol (translateSet U q \ U) := by
  have hV := translate_finite hU q
  exact measureReal_union (Set.disjoint_left.mpr fun _ ha hb => ha.2 hb.1)
    (hV.1.measurableSet.diff hU.1.measurableSet) (sdiff_finite hU _) (sdiff_finite hV _)

theorem fluctuation_eq {f : Euc d → ℝ} (hU : IsOpen U) (hV : IsOpen V) (hf : Test f) :
    (∫ x in U, f x) - (∫ x in V, f x) =
    (∫ x in U \ V, f x) - (∫ x in V \ U, f x) := by
  have hi := hU.measurableSet.inter hV.measurableSet
  have h1 : U \ V = U \ (U ∩ V) := by ext; simp
  have h2 : V \ U = V \ (U ∩ V) := by ext; simp
  rw [h1, h2, setIntegral_sdiff hi hf.int.integrableOn inter_subset_left,
    setIntegral_sdiff hi hf.int.integrableOn inter_subset_right]
  ring

theorem cutoff_sdiff (hU : IsFiniteVolOpen U) (hV : IsFiniteVolOpen V) {δ : ℝ} (hδ : 0 < δ) :
    ∃ f : Euc d → ℝ, Test f ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
      vol (U \ V) ≤ δ + ((∫ x in U, f x) - (∫ x in V, f x)) := by
  obtain ⟨K, hk, hc, hδ'⟩ := hU.1.measurableSet.exists_isCompact_sdiff_lt hU.2.2.ne
    (ENNReal.ofReal_pos.mpr hδ).ne'
  obtain ⟨f, hf, hfb, h1, h0⟩ := cutoff hc hU.1 hk
  refine ⟨f, hf, hfb, ?_⟩
  rw [fluctuation_eq hU.1 hV.1 hf]
  have hz : (∫ x in V \ U, f x) = 0 := by
    rw [setIntegral_congr_fun (hV.1.measurableSet.diff hU.1.measurableSet)
      (g := fun _ => 0) (fun _ hx => h0 _ hx.2)]
    simp
  rw [hz, sub_zero]
  have hh : vol ((U \ V) \ K) ≤ δ := by
    have ht : volume ((U \ V) \ K) < ENNReal.ofReal δ :=
      lt_of_le_of_lt (measure_mono (Set.sdiff_subset_sdiff_left Set.sdiff_subset)) hδ'
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top ht.le).trans_eq (ENNReal.toReal_ofReal hδ.le)
  have he : vol ((U \ V) ∩ K) = ∫ x in (U \ V) ∩ K, f x := by
    rw [setIntegral_congr_fun ((hU.1.measurableSet.diff hV.1.measurableSet).inter hc.measurableSet)
      (g := fun _ => 1) (fun _ hx => h1 _ hx.2), setIntegral_const, smul_eq_mul, mul_one]
    rfl
  have hi : vol ((U \ V) ∩ K) ≤ ∫ x in U \ V, f x := by
    rw [he]
    exact setIntegral_mono_set hf.int.integrableOn (Eventually.of_forall fun x => (hfb x).1)
      (Eventually.of_forall fun _ hx => hx.1)
  exact (measureReal_sdiff_add_inter hc.measurableSet (sdiff_finite hU V)).symm.le.trans
    (add_le_add hh hi)

theorem fluctuation_upper (hU : IsFiniteVolOpen U) (hV : IsFiniteVolOpen V) {c : ℝ}
    (H : ∀ f : Probe d, (∫ x in U, f.val x) - (∫ x in V, f.val x) ≤ c) :
    vol (V \ U) + vol (U \ V) ≤ c := by
  have ht : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hlim := (ht.add ht).add_const c
  rw [zero_add, zero_add] at hlim
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  obtain ⟨f, hf, hf1, h1⟩ := cutoff_sdiff hU hV hδ
  obtain ⟨g, hg, hg1, h2⟩ := cutoff_sdiff hV hU hδ
  have hb (x) : |(f - g) x| ≤ 1 := by
    rw [Pi.sub_apply, abs_sub_le_iff]
    constructor <;> linarith [(hf1 x).1, (hf1 x).2, (hg1 x).1, (hg1 x).2]
  have he := H ⟨f - g, hf.sub hg, hb⟩
  simp only [Pi.sub_apply, integral_sub hf.int.integrableOn hg.int.integrableOn] at he
  linarith

theorem translate_integral (hU : IsOpen U) (q : Euc d) (f : Euc d → ℝ) :
    (∫ x in translateSet U q, f x) = ∫ x in U, f (x + q) := by
  rw [← integral_indicator (translate_open hU q).measurableSet,
    ← integral_indicator hU.measurableSet, ← integral_add_right_eq_self _ q]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [Set.indicator, translateSet]

theorem integral_probe_deriv (hU : IsFiniteVolOpen U) (f : Probe d) (z : Euc d) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ x in U, f.val (x + s • z))
      (∫ x in U, fderiv ℝ f.val (x + t • z) z) t := by
  have hf := f.property.1
  have hc := hf.1.continuous_fderiv one_ne_zero
  obtain ⟨C, hC⟩ := (hf.2.fderiv ℝ).exists_bound_of_continuous hc
  let F (s : ℝ) (x : Euc d) := f.val (x + s • z)
  let G (s : ℝ) (x : Euc d) := fderiv ℝ f.val (x + s • z) z
  have hF (s) : Continuous (F s) := hf.1.continuous.comp (continuous_id.add continuous_const)
  have hG (s) : Continuous (G s) :=
    (hc.comp (continuous_id.add continuous_const)).clm_apply continuous_const
  have hi : IntegrableOn (F t) U := by
    refine (integrableOn_const hU.2.2.ne (C := (1 : ℝ))).mono' (hF t).aestronglyMeasurable ?_
    exact Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact f.property.2 _
  have hd (x : Euc d) (s : ℝ) : HasDerivAt (fun a : ℝ => F a x) (G s x) s := by
    have hh : HasDerivAt (fun a : ℝ => x + a • z) z s := by
      simpa using ((hasDerivAt_id' s).smul_const z).const_add x
    exact (hf.diff _).hasFDerivAt.comp_hasDerivAt s hh
  have hb (x : Euc d) (s : ℝ) : ‖G s x‖ ≤ C * ‖z‖ :=
    ((fderiv ℝ f.val (x + s • z)).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg z))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    (bound := fun _ => C * ‖z‖) (x₀ := t) (s := univ) (μ := volume.restrict U) univ_mem
    (Eventually.of_forall fun s => (hF s).aestronglyMeasurable) hi
    (hG t).aestronglyMeasurable (Eventually.of_forall fun x s _ => hb x s)
    (integrableOn_const hU.2.2.ne) (Eventually.of_forall fun x s _ => hd x s)).2



theorem div_scalar (hf : Test f) (v x : E d) :
    divField (fun y => f y • v) x = fderiv ℝ f x v := by
  have h : HasFDerivAt (fun y => f y • v) ((fderiv ℝ f x).smulRight v) x :=
    (hf.diff x).hasFDerivAt.smul_const v
  unfold divField
  rw [h.fderiv]
  simpa [map_sum, ContinuousLinearMap.smulRight_apply, mul_comm] using
    congrArg (fderiv ℝ f x) (basis_decomp v)

theorem probe_estimate {e : E d} (ha : BddAbove (crossFluxes U e))
    (f : Probe d) (q z : E d) (hz : ⟪z,e⟫_ℝ = 0) (hb : ‖z‖ ≤ 1) :
    (∫ x in U, fderiv ℝ f.val (x + q) z) ≤ crossArea U e := by
  let g (x) := f.val (x + q)
  have hg : Test g :=
    ⟨f.property.1.1.comp (contDiff_id.add (contDiff_const (c := q))),
      f.property.1.2.comp_homeomorph (Homeomorph.addRight q)⟩
  apply le_csSup ha
  refine ⟨fun x => g x • z, hg.1.smul contDiff_const,
    hg.2.comp_left (g := fun t => t • z) (zero_smul _ _), ?_, ?_⟩
  · intro x
    rw [norm_smul,Real.norm_eq_abs,real_inner_smul_left,hz,mul_zero]
    exact ⟨(mul_le_of_le_one_left (norm_nonneg _) (f.property.2 _)).trans hb,rfl⟩
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    rw [div_scalar hg]
    have hx : HasFDerivAt (fun y : E d => y + q) (ContinuousLinearMap.id ℝ (E d)) x :=
      (hasFDerivAt_id x).add_const q
    have he := (f.property.1.diff _).hasFDerivAt.comp x hx
    rw [show fderiv ℝ g x = _ from he.fderiv]
    rfl

theorem segment {e : E d} (hU : IsFiniteVolOpen U) (ha : BddAbove (crossFluxes U e))
    (z : E d) (hz : ⟪z,e⟫_ℝ = 0) (hb : ‖z‖ ≤ 1) {r : ℝ} (hr : 0 < r) :
    shiftGap U (r • z) ≤ crossArea U e * r := by
  rw [shiftGap_eq hU]
  apply fluctuation_upper (translate_finite hU _) hU
  intro f
  rw [translate_integral hU.1]
  obtain ⟨t, _, ht⟩ := exists_hasDerivAt_eq_slope _ _ hr
    (show Continuous (fun s : ℝ => ∫ x in U, f.val (x + s • z)) from
      continuous_iff_continuousAt.mpr (fun s => (integral_probe_deriv hU f z s).continuousAt)).continuousOn
    (fun s _ => integral_probe_deriv hU f z s)
  simp only [zero_smul, add_zero, sub_zero] at ht
  rw [← div_le_iff₀ hr, ← ht]
  exact probe_estimate ha f _ _ hz hb

theorem shiftGap_eq_change (U : Set (E d)) (q : E d) : shiftGap U q = change U q := by
  have he : shift U q = translateSet U q := by ext x; simp [shift_preimage,translateSet,sub_eq_add_neg]
  rw [change,he,symmDiff_def]
  rfl

end Variation

theorem transverse_bv (d : ℕ) : TransverseBV d := by
  intro U hU e _ ha r hr
  refine csSup_le ⟨_,0,by simp,by simpa using hr.le,rfl⟩ ?_
  rintro _ ⟨q,hq,hn,rfl⟩
  have hz : ‖r⁻¹ • q‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),inv_mul_le_iff₀ hr,mul_one]
    exact hn
  have h := Variation.segment hU.finiteOpen ha (r⁻¹ • q)
    (by rw [real_inner_smul_left,hq,mul_zero]) hz hr
  rwa [smul_inv_smul₀ hr.ne',Variation.shiftGap_eq_change,mul_comm] at h

theorem proved_axis_geometry {d : ℕ} (hd : 1 ≤ d) : AxisGeometry d :=
  axis_geometry hd (transverse_bv d)

end DrumProof
