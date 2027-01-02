-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.StackPacking
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace Stack
open Variation
variable {d : ℕ} {U V : Set (E d)} {e : E d} {R : ℝ}

theorem fluctuation_le (hU : IsFiniteVolOpen U) (hV : IsFiniteVolOpen V) (f : Probe d) :
    (∫ x in U, f.val x) - (∫ x in V, f.val x) ≤ vol (V \ U) + vol (U \ V) := by
  rw [fluctuation_eq hU.1 hV.1 f.property.1]
  have hu := integral_mono (f.property.1.int.integrableOn (s := U \ V))
    (integrableOn_const (measure_ne_top_of_subset sdiff_subset hU.2.2.ne) (C := (1 : ℝ)))
    (fun x => (abs_le.mp (f.property.2 x)).2)
  have hv := integral_mono (integrableOn_const (measure_ne_top_of_subset sdiff_subset hV.2.2.ne) (C := (-1 : ℝ)))
    (f.property.1.int.integrableOn (s := V \ U)) (fun x => (abs_le.mp (f.property.2 x)).1)
  simp only [setIntegral_const, smul_eq_mul, mul_one, mul_neg, Measure.real] at hu hv
  unfold vol
  linarith


theorem scalar_bound (h : Stack U e R) (f : Probe d)
    {z : E d} (hz : ⟪z,e⟫_ℝ = 0) (hb : ‖z‖ ≤ 1) :
    (∫ x in U, fderiv ℝ f.val x z) ≤ 2 * vol (container d R) := by
  have hU := h.1.finiteOpen
  have ht := (hasDerivAt_iff_tendsto_slope_zero.mp
    (integral_probe_deriv hU f z 0)).mono_left (nhdsGT_le_nhdsNE _)
  simp only [zero_smul, add_zero, zero_add, smul_eq_mul, inv_mul_eq_div] at ht
  refine le_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [div_le_iff₀ (show 0 < r from hr),← translate_integral hU.1]
  have hs := h.change_bound hz hb (show 0 < r from hr)
  rw [← shiftGap_eq_change,shiftGap_eq hU] at hs
  exact (fluctuation_le (translate_finite hU _) hU f).trans hs

def tangent (e : E d) (i : Fin d) : E d :=
  EuclideanSpace.single i 1 - ⟪EuclideanSpace.single i 1,e⟫_ℝ • e

theorem tangent_norm (he : ‖e‖ = 1) (i : Fin d) : ‖tangent e i‖ ≤ 1 := by
  simpa [tangent] using (split_norm he (EuclideanSpace.single i 1)).2

theorem tangent_orthogonal (he : ‖e‖ = 1) (i : Fin d) : ⟪tangent e i,e⟫_ℝ = 0 := by
  simp [tangent,inner_sub_left,real_inner_smul_left,he]

theorem tangent_trace (e : E d) (A : E d →L[ℝ] E d) (ha : ⟪A e,e⟫_ℝ = 0) :
    (∑ i, A (tangent e i) i) = ∑ i : Fin d, A (EuclideanSpace.single i 1) i := by
  have he : ∑ i, e i * (A e) i = 0 := by
    rw [← ha, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct]
  simp [tangent,EuclideanSpace.inner_single_left,map_sub,Finset.sum_sub_distrib, he]

theorem deriv_orthogonal {X : E d → E d} (hX : ContDiff ℝ 1 X)
    (ho : ∀ x, ⟪X x,e⟫_ℝ = 0) (x : E d) : ⟪fderiv ℝ X x e,e⟫_ℝ = 0 := by
  let f := innerSL ℝ e
  have hx := f.hasFDerivAt.comp x ((hX.differentiable one_ne_zero x).hasFDerivAt)
  have hh : f ∘ X = fun _ => 0 := by
    funext y
    change ⟪e,X y⟫_ℝ = 0
    rw [real_inner_comm,ho]
  rw [hh] at hx
  have ha := hx.fderiv
  rw [fderiv_const_apply] at ha
  rw [real_inner_comm]
  exact (congrArg (fun g : E d →L[ℝ] ℝ => g e) ha).symm

theorem component_integral (h : Stack U e R) {X : E d → E d} (hX : ContDiff ℝ 1 X)
    (hc : HasCompactSupport X) (hb : ∀ x, ‖X x‖ ≤ 1) (i : Fin d) :
    (∫ x in U, fderiv ℝ X x (tangent e i) i) ≤ 2 * vol (container d R) := by
  let p := EuclideanSpace.proj (𝕜 := ℝ) i
  have ht : Test (p ∘ X) := ⟨p.contDiff.comp hX,hc.comp_left (g := p) p.map_zero⟩
  have hp : ∀ x, |(p ∘ X) x| ≤ 1 := fun x =>
    (PiLp.norm_apply_le (X x) i).trans (hb x)
  have hh := h.scalar_bound ⟨p ∘ X,ht,hp⟩ (tangent_orthogonal h.2.1 i) (tangent_norm h.2.1 i)
  refine le_trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun x => ?_))) hh
  rw [(p.hasFDerivAt.comp x (hX.differentiable one_ne_zero x).hasFDerivAt).fderiv]
  rfl

theorem flux_upper (h : Stack U e R) (a : ℝ) (ha : a ∈ crossFluxes U e) :
    a ≤ d * (2 * vol (container d R)) := by
  obtain ⟨X,hX,hc,hb,rfl⟩ := ha
  have he (x : E d) : divField X x = ∑ i, fderiv ℝ X x (tangent e i) i :=
    (tangent_trace e _ (deriv_orthogonal hX (fun x => (hb x).2) x)).symm
  have hint (i : Fin d) : IntegrableOn (fun x => fderiv ℝ X x (tangent e i) i) U := by
    let p := EuclideanSpace.proj (𝕜 := ℝ) i
    have hd := (hX.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := tangent e i))
    exact ((p.continuous.comp hd).integrable_of_hasCompactSupport
      ((hc.fderiv_apply ℝ (tangent e i)).comp_left (g := p) p.map_zero)).integrableOn
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => hint i)]
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => h.component_integral hX hc (fun x => (hb x).1) i)

end Stack

/-- Uniform sectional perimeter in the transverse distributional formulation, directly
from convexity of almost every slice and the common cylindrical container. -/
theorem stack_area (d : ℕ) : StackArea d := by
  intro R vR
  let b := d * (2 * vol (Stack.container d R))
  have hb : 0 ≤ b := mul_nonneg (by positivity) (mul_nonneg (by norm_num) (vol_nonneg _))
  refine ⟨b+1,by positivity,?_⟩
  intro U e h
  exact ⟨⟨b,fun a ha => h.flux_upper a ha⟩,
    (csSup_le ⟨0,zero_cross U e⟩ h.flux_upper).trans (le_add_of_nonneg_right zero_le_one)⟩

end DrumProof
