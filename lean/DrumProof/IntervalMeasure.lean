-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.BallConditions
public import DrumProof.SliceVolume
public import DrumProof.Grid
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid
open Set MeasureTheory Real
open scoped ENNReal

set_option autoImplicit false

variable {d : ℕ} {Z : Set (E d)} {e : E d}

theorem BoxUnion.isOpen (hz : BoxUnion Z) : IsOpen Z := by
  obtain ⟨s,rfl⟩ := hz
  exact isOpen_biUnion fun p _ => open_box p

theorem BoxUnion.isBounded (hz : BoxUnion Z) : Bornology.IsBounded Z := by
  obtain ⟨s,rfl⟩ := hz
  refine (Bornology.isBounded_biUnion_finset s).mpr fun p _ => ?_
  have hc : Continuous (@WithLp.toLp 2 (Fin d → ℝ)) :=
    PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)
  have hk : IsCompact (Icc p.1.ofLp p.2.ofLp) := isCompact_Icc
  refine (hk.image hc).isBounded.subset fun x hx => ?_
  exact ⟨x.ofLp,⟨fun i => (hx i).1.le,fun i => (hx i).2.le⟩,rfl⟩

/-- Average transverse mass of the sections of Z over (a,b].
The measure is zero when b ≤ a. -/
def intervalMeasure (Z : Set (E d)) {e : E d} (f : Frame e) (a b : ℝ) :
    Measure (E (d-1)) :=
  ENNReal.ofReal ((b-a)⁻¹) •
    (volume.restrict ((f.point ⁻¹' Z) ∩ (Ioc a b ×ˢ univ))).map Prod.snd

theorem intervalMeasure_univ (Z : Set (E d)) (f : Frame e) (a b : ℝ) :
    intervalMeasure Z f a b univ =
      ENNReal.ofReal ((b-a)⁻¹) * volume ((f.point ⁻¹' Z) ∩ (Ioc a b ×ˢ univ)) := by
  rw [intervalMeasure,smul_apply,smul_eq_mul,Measure.map_apply measurable_snd
    MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ]

theorem interval_finite (hz : BoxUnion Z) (he : ‖e‖ = 1) (f : Frame e) (a b : ℝ) :
    IsFiniteMeasure (intervalMeasure Z f a b) := by
  constructor
  rw [intervalMeasure_univ]
  refine (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (measure_ne_top_of_subset inter_subset_left ?_)).lt_top
  rw [(f.measure_preserving he).measure_preimage hz.isOpen.measurableSet.nullMeasurableSet]
  exact hz.isBounded.measure_lt_top.ne

/-- Integration against the transverse pushforward, before taking sections. -/
theorem intervalMeasure_lintegral (Z : Set (E d)) (f : Frame e) (a b : ℝ)
    {g : E (d-1) → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ y, g y ∂intervalMeasure Z f a b) =
      ENNReal.ofReal ((b-a)⁻¹) * ∫⁻ z in (f.point ⁻¹' Z) ∩ (Ioc a b ×ˢ univ), g z.2 := by
  rw [intervalMeasure,lintegral_smul_measure,smul_eq_mul,lintegral_map hg measurable_snd]

/-- The length-weighted integral is the integral of the section integrals.
This identity also holds for infinite nonnegative integrals. -/
theorem interval_lintegral (hz : MeasurableSet Z) (f : Frame e) {a b : ℝ} (hab : a < b)
    {g : E (d-1) → ℝ≥0∞} (hg : Measurable g) :
    ENNReal.ofReal (b-a) * (∫⁻ y, g y ∂intervalMeasure Z f a b) =
      ∫⁻ t in Ioc a b, ∫⁻ y in sectionAt Z f t, g y := by
  have hm := hz.preimage f.continuous_point.measurable
  have hmg : Measurable (fun z : ℝ × E (d-1) => g z.2) := hg.comp measurable_snd
  have hp := sub_pos.mpr hab
  rw [intervalMeasure_lintegral Z f a b hg,← mul_assoc,← ENNReal.ofReal_mul hp.le,
    mul_inv_cancel₀ hp.ne',ENNReal.ofReal_one,one_mul,← Measure.restrict_restrict hm,
    ← lintegral_indicator hm,Measure.volume_eq_prod,
    setLIntegral_prod _ (hmg.indicator hm).aemeasurable,
    Measure.restrict_univ]
  apply lintegral_congr
  intro t
  have ht : MeasurableSet (sectionAt Z f t) :=
    hm.preimage (measurable_const.prodMk measurable_id)
  exact lintegral_indicator ht g

/-- Real-valued pushforward formula for a potential on the transverse space. -/
theorem interval_integral (Z : Set (E d)) (f : Frame e) {a b : ℝ} (hab : a < b)
    {g : E (d-1) → ℝ} (hg : Measurable g) :
    (b-a) * (∫ y, g y ∂intervalMeasure Z f a b) =
      ∫ z in (f.point ⁻¹' Z) ∩ (Ioc a b ×ˢ univ), g z.2 := by
  have hp := sub_pos.mpr hab
  rw [intervalMeasure,integral_smul_measure,smul_eq_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hp.le),mul_inv_cancel_left₀ hp.ne',
    integral_map measurable_snd.aemeasurable hg.aestronglyMeasurable]

theorem interval_mass (Z : Set (E d)) (f : Frame e) {a b : ℝ} (hab : a < b) :
    (b-a) * (intervalMeasure Z f a b).real univ =
      volume.real ((f.point ⁻¹' Z) ∩ (Ioc a b ×ˢ univ)) := by
  have hp := sub_pos.mpr hab
  rw [Measure.real,intervalMeasure_univ,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hp.le),mul_inv_cancel_left₀ hp.ne']
  rfl

theorem interval_sum (hz : BoxUnion Z) (he : ‖e‖ = 1) (f : Frame e)
    {n : ℕ} {a : ℕ → ℝ} (ha : ∀ j < n, a j < a (j+1)) :
    (∑ j : Fin n, (a (j.val+1) - a j.val) *
      (intervalMeasure Z f (a j.val) (a (j.val+1))).real Set.univ) ≤ vol Z := by
  let S := fun j : Fin n => (f.point ⁻¹' Z) ∩ (Ioc (a j.val) (a (j.val+1)) ×ˢ univ)
  have hm := hz.isOpen.measurableSet.preimage f.continuous_point.measurable
  have hv := (f.measure_preserving he).measure_preimage hz.isOpen.measurableSet.nullMeasurableSet
  have hf : volume (f.point ⁻¹' Z) ≠ ⊤ := hv.trans_ne hz.isBounded.measure_lt_top.ne
  have hmono : MonotoneOn a (Iic n) := (strictMonoOn_Iic_of_lt_succ ha).monotoneOn
  have hsep (i j : Fin n) (h : i < j) : Disjoint (S i) (S j) := by
    have hij : a (i.val+1) ≤ a j.val := hmono i.isLt j.isLt.le h
    exact disjoint_left.mpr fun _ hi hj => (hi.2.1.2.trans hij).not_gt hj.2.1.1
  have hd : Pairwise (fun i j => Disjoint (S i) (S j)) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hsep i j h
    · exact (hsep j i h).symm
  have hs : ∀ j, S j ⊆ f.point ⁻¹' Z := fun _ => inter_subset_left
  calc
    _ = ∑ j : Fin n, volume.real (S j) :=
      Finset.sum_congr rfl fun j _ => interval_mass Z f (ha j.val j.isLt)
    _ = volume.real (⋃ j, S j) :=
      (measureReal_iUnion_fintype hd
        (fun _ => hm.inter (measurableSet_Ioc.prod MeasurableSet.univ))
        (fun j => measure_ne_top_of_subset (hs j) hf)).symm
    _ ≤ volume.real (f.point ⁻¹' Z) := measureReal_mono (iUnion_subset hs) hf
    _ = vol Z := congrArg ENNReal.toReal hv

end DrumProof.Grid
