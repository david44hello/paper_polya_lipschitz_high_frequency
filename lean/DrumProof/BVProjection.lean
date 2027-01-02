-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.GeomResults
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

namespace BV
open Geom Rough
open scoped symmDiff
variable {d : ℕ} {U O : Set (E d)} {e : E d} {f : Frame e} {C : ℝ}
    {μ : Measure (E d)} {n : E d → E d}
    {ν : ℝ → Measure (E (d-1))} {σ : E (d-1) → Measure ℝ}

variable [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
theorem point_chart (f : Frame e) (he : ‖e‖ = 1) (z : ℝ × E (d-1)) :
    Geom.chart f he (f.point z) = z := by
  let h : Function.Surjective (f.join he) := by
    intro x
    obtain ⟨y,hy⟩ := f.point_surjective he x
    exact ⟨WithLp.toLp 2 y,hy⟩
  exact congrArg WithLp.ofLp ((LinearIsometryEquiv.ofSurjective
    (f.join he) h).symm_apply_apply (WithLp.toLp 2 z))

omit [IsFiniteMeasure μ] in
theorem Transverse.restrict (h : Transverse U f C ν) (he : ‖e‖ = 1)
    {A : Set (ℝ × E (d-1))} (ha : IsOpen A) :
    Integrable (Geom.portion ν A) ∧
    IsLUB (values U (Geom.chart f he ⁻¹' A) (fun v => ⟪v,e⟫_ℝ = 0))
      (∫ x, Geom.portion ν A x) := by
  have hm := h.slicing _ (ha.preimage (Geom.chart_cont f he))
  have hpre : f.point ⁻¹' (Geom.chart f he ⁻¹' A) = A := by
    ext z
    simp only [mem_preimage,point_chart]
  rwa [hpre] at hm

omit [IsFiniteMeasure μ] in
theorem Transverse.slices (h : Transverse U f C ν) (he : ‖e‖ = 1) :
    Slices U f C ν := by
  refine ⟨h.finite,h.bounded,h.tangent,fun _ ha => (h.restrict he ha).1,?_⟩
  have hm := (h.slicing _ isOpen_univ).2
  have eq : values U univ (fun v => ⟪v,e⟫_ℝ = 0) = crossFluxes U e := by
    ext b
    constructor
    · rintro ⟨X,⟨hc,hs,hn,_⟩,hx,rfl⟩
      exact ⟨X,hc,hs,fun x => ⟨hn x,hx x⟩,rfl⟩
    rintro ⟨X,hc,hs,hx,rfl⟩
    exact ⟨X,⟨hc,hs,fun x => (hx x).1,subset_univ _⟩,fun x => (hx x).2,rfl⟩
  rw [eq] at hm
  simp only [preimage_univ,Geom.portion] at hm
  exact hm.unique (isLUB_csSup ⟨0,zero_cross U e⟩ ⟨_,hm.1⟩)

omit [IsFiniteMeasure μ] in
theorem Slicing.facts (h : Slicing d C) : SectionFacts d C := by
  intro U hU e he hb f
  obtain ⟨ν,hν⟩ := h U hU e he hb f
  exact ⟨ν,hν.slices he⟩

omit [IsFiniteMeasure μ] in
theorem Test.project {X : E d → E d} (hx : Test O X) (he : ‖e‖ = 1) :
    Test O (fun x => proj e (X x)) := by
  have hc : ContDiff ℝ 1 (fun x => ⟪X x,e⟫_ℝ • e) :=
    (hx.1.inner ℝ contDiff_const).smul contDiff_const
  have ht : tsupport (fun x => proj e (X x)) ⊆ tsupport X := by
    refine closure_mono ?_
    intro x h
    exact fun hz => h (by simp [proj,show X x = 0 from hz])
  exact ⟨hx.1.sub hc,hx.2.1.comp_left (g := proj e) (by simp [proj]),
    fun x => (split_norm he (X x)).2.trans (hx.2.2.1 x),ht.trans hx.2.2.2⟩

omit [IsFiniteMeasure μ] in
theorem PerimeterData.project (h : PerimeterData U μ n) (he : ‖e‖ = 1) (O : Set (E d)) :
    values U O (fun v => ⟪v,e⟫_ℝ = 0) = pairing O μ (fun p => proj e (n p)) := by
  ext r
  constructor
  · rintro ⟨X,hX,hp,rfl⟩
    refine ⟨X,hX,?_⟩
    rw [h.polar X hX.1 hX.2.1]
    simp only [proj,inner_sub_right,real_inner_smul_right,hp,mul_zero,sub_zero]
  rintro ⟨X,hX,rfl⟩
  have hx := hX.project he
  refine ⟨_,hx,fun x => by simp [proj,inner_sub_left,real_inner_smul_left,he],?_⟩
  rw [h.polar _ hx.1 hx.2.1]
  apply integral_congr_ae
  filter_upwards with p
  rw [proj,proj,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm e (n p),mul_comm]

theorem PerimeterData.coarea (h : PerimeterData U μ n) (hd : Duality d)
    (he : ‖e‖ = 1) (hs : Transverse U f C ν) : Coarea f he ν μ n := by
  intro A ha
  have hm := (hs.restrict he ha).2
  rw [h.project he] at hm
  have hg : Measurable (fun p => proj e (n p)) := by
    have := h.normal
    unfold proj
    fun_prop
  have hg' (x) : ‖proj e (n x)‖ ≤ 1 := (split_norm he _).2.trans_eq (h.unit _)
  rw [integral_indicator (ha.measurableSet.preimage (chart_cont f he).measurable)]
  exact hm.unique (hd μ inferInstance _ hg hg' _ (ha.preimage (chart_cont f he)))

end BV

end DrumProof.Grid.Frequency
