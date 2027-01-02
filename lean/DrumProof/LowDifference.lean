-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.SectionErrors
public import DrumProof.ActionForms
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

variable {m : ℕ} {v u : E m → ℝ} {ν : Measure (E m)} {δ C : ℝ}

def lowSquare (ν : Measure (E m)) (u : E m → ℝ) := ∫ y, low u y ^ 2 ∂ν

theorem low_square_bound {S : Set (E m)} (hν : ν ≤ volume) (hu : u ∈ testFunctions S) :
    lowSquare ν u ≤ mass u := by
  rw [lowSquare,low_portion]
  obtain ⟨hi,hp⟩ := portion_energy hu (measurableSet_ball (x := (0:E m)) (ε := 1))
  obtain ⟨ha,hm⟩ := amplitude_mass hu
  apply (integral_mono_measure hν (Eventually.of_forall fun _ => sq_nonneg _) hi).trans
  exact hp.trans ((setIntegral_le_integral ha.norm.integrable_sq
    (Eventually.of_forall fun _ => sq_nonneg _)).trans_eq hm)

theorem low_difference (hν : ν ≤ volume)
    (hu : u ∈ testFunctions univ) (hv : v ∈ testFunctions univ)
    (hd : 0 < δ) (hs : δ ≤ 1) (hc : 0 ≤ C)
    (hx : mass u ≤ C) (hy : mass (v-u) ≤ δ^2*C) :
    |lowSquare ν v - lowSquare ν u| ≤ 3*δ*C := by
  let T := testFunctions (univ : Set (E m))
  obtain ⟨P,hP⟩ := portion_map T.subtype (fun x => x.property) hν
    (measurableSet_ball (x := (0:E m)) (ε := 1))
  have he (x : T) : ‖P x‖^2 = lowSquare ν x.val := by
    rw [lowSquare,low_portion]
    exact (hP x).2
  let x : T := ⟨u,hu⟩
  let y : T := ⟨v,hv⟩
  have hi : ‖P x‖^2 ≤ C := (he x).le.trans ((low_square_bound hν hu).trans hx)
  have hj : ‖P (y-x)‖^2 ≤ δ^2*C :=
    (he _).le.trans ((low_square_bound hν (T.sub_mem hv hu)).trans hy)
  exact (show |lowSquare ν y.val - lowSquare ν x.val| ≤ 3*δ*C by
    rw [← he y,← he x]; exact short_norm_difference (x := x) (y := y) P hd hs hc hi hj)

variable {d : ℕ} {F Z : Set (E d)} {e : E d} {g : E d → ℝ} {R l s t : ℝ}

/-- A single interpolated value may be compared to every actual low
component on the cell, even when the potential changes with height. -/
theorem low_average (f : Frame e) (he : ‖e‖ = 1) (hf : F ⊆ ball 0 R)
    (hz : BoxUnion Z) (hu : g ∈ testFunctions F) (hc : 0 ≤ C) (hb : TrialBounds g C)
    (hl : l < s) (ht : t ∈ Icc l s) (hd : 0 < δ) (hs : δ ≤ 1) (hw : s-l ≤ δ) :
    (∫ z in Ioc l s, localMass Z f g z) ≤
      (s-l) * (lowSquare (intervalMeasure Z f l s) (pathValue f g l s t) +
        3*δ*massRate (d-1) C R) := by
  have hn : 1 ≤ d := by
    by_contra! h
    have h0 : d = 0 := by omega
    subst d
    have : e = 0 := Subsingleton.elim _ _
    simp [this] at he
  let v := pathValue f g l s t
  have hv : v ∈ testFunctions univ := path_test f hu _ _ _
  have hv' : Continuous (low v) := by
    rw [low_portion]
    exact portion_continuous hv measurableSet_ball
  let G := fun z => ∫ y in sectionAt Z f z, low v y ^ 2
  have hi : Integrable ((f.point ⁻¹' Z).indicator (fun x => low v x.2 ^ 2)) (volume.prod volume) := by
    have hm := hz.isOpen.measurableSet.preimage f.continuous_point.measurable
    have hZ : volume Z ≠ ⊤ := hz.isBounded.measure_lt_top.ne
    have hfin : (volume.prod volume) (f.point ⁻¹' Z) ≠ ⊤ :=
      ((f.measure_preserving he).measure_preimage hz.isOpen.measurableSet.nullMeasurableSet).trans_ne hZ
    let μ := (volume.prod volume).restrict (f.point ⁻¹' Z)
    let _ : IsFiniteMeasure μ := ⟨by unfold μ; rw [Measure.restrict_apply_univ]; exact hfin.lt_top⟩
    have ha : IsFiniteMeasure (μ.map Prod.snd) := inferInstance
    have hk := portion_square hv (measurableSet_ball (x := (0:E (d-1))) (ε := 1)) (μ.map Prod.snd)
    rw [← low_portion] at hk
    have hx : IntegrableOn (fun x => low v x.2 ^ 2) (f.point ⁻¹' Z) (volume.prod volume) :=
      hk.comp_measurable measurable_snd
    exact hx.integrable_indicator hm
  have hG : Integrable G := by
    have hx := hi.integral_prod_left
    refine hx.congr (Eventually.of_forall fun z => ?_)
    change (∫ y, (sectionAt Z f z).indicator (fun y => low v y ^ 2) y) = _
    exact integral_indicator (Slice.open_section hz.isOpen f z).measurableSet
  have hg : (∫ z in Ioc l s, G z) = (s-l) * lowSquare (intervalMeasure Z f l s) v := by
    rw [lowSquare,interval_integral Z f hl (g := fun y => low v y ^ 2) (hv'.pow 2).measurable]
    have hm := hz.isOpen.measurableSet.preimage f.continuous_point.measurable
    rw [← Measure.restrict_restrict hm,← integral_indicator hm,Measure.volume_eq_prod,
      setIntegral_prod _ hi.integrableOn,Measure.restrict_univ]
    apply integral_congr_ae
    filter_upwards with z
    exact (integral_indicator (Slice.open_section hz.isOpen f z).measurableSet).symm
  let b := 3*δ*massRate (d-1) C R
  have h₀ : IntegrableOn (fun _ : ℝ => b) (Ioc l s) volume := integrableOn_const (by simp)
  apply (setIntegral_mono_on (local_total hn f he hz hu).1.integrableOn
    (hG.integrableOn.add h₀) measurableSet_Ioc ?_).trans_eq
  · simp only [Pi.add_apply]
    rw [integral_add hG.integrableOn h₀,hg,setIntegral_const,Real.volume_real_Ioc_of_le hl.le,
      smul_eq_mul,mul_add]
  intro z hz'
  have h₁ := (section_rates f he hf hu hb z).1
  have h₂ := path_cross_mass f he hf hu hc hb hl ht (Ioc_subset_Icc_self hz') hw
  have h := low_difference (Measure.restrict_le_self (s := sectionAt Z f z))
    (section_univ f hu z) hv hd hs (massRate_nonneg _ _ _) h₁ h₂
  change lowSquare (volume.restrict (sectionAt Z f z)) (sectionFn f g z) ≤
    lowSquare (volume.restrict (sectionAt Z f z)) v + b
  unfold b
  linarith only [(abs_le.mp h).1]

end DrumProof.Grid.Frequency
