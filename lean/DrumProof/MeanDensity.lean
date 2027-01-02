-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.SectionSpace
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open MeasureTheory Set Filter
open scoped InnerProductSpace Topology

set_option autoImplicit false

/-- Testing against the indicator of the part of s inside D integrates
each section over all of s, since sections vanish off D. -/
private theorem section_indicator_test {m : ℕ} {D s : Set (E m)}
    (hD : MeasurableSet D) (hs : MeasurableSet s) (hf : volume s ≠ ⊤) :
    ∃ f : sectionSpace hD, (∫ x, |f.val x|) ≤ volume.real s ∧
      ∀ u : sectionSpace hD, ⟪u,f⟫_ℝ = ∫ x in s, u.val x := by
  have ht := hs.inter hD
  have hfin : volume (s ∩ D) ≠ ⊤ := measure_ne_top_of_subset inter_subset_left hf
  let g : RealSpace m := indicatorConstLp 2 ht hfin (1 : ℝ)
  have hg : ⇑g =ᵐ[volume] (s ∩ D).indicator (fun _ => (1 : ℝ)) := indicatorConstLp_coeFn
  have hmem : g ∈ sectionSpace hD := by
    rw [section_iff]
    filter_upwards [hg] with x hx hn
    rw [hx,indicator_of_notMem (show x ∉ s ∩ D from fun h => hn h.2)]
  refine ⟨⟨g,hmem⟩,?_,?_⟩
  · change (∫ x, |g x|) ≤ _
    refine le_trans (b := volume.real (s ∩ D)) ?_ (measureReal_mono inter_subset_left hf)
    rw [← integral_indicator_one ht]
    apply le_of_eq
    apply integral_congr_ae
    filter_upwards [hg] with x hx
    by_cases h : x ∈ s ∩ D <;> simp [hx,h]
  · intro u
    rw [real_inner_comm]
    change ⟪indicatorConstLp 2 ht hfin (1 : ℝ),u.val⟫_ℝ = _
    rw [L2.inner_indicatorConstLp_one]
    symm
    apply setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hs.nullMeasurableSet inter_subset_left
    filter_upwards [section_support hD u] with x hx h
    exact hx (fun hd => h.2 ⟨h.1,hd⟩)

/-- An L¹ bound on the finite family of coefficients bounds the sum of
the squared section values almost everywhere, by Lebesgue differentiation. -/
theorem mean_density {m N : ℕ} {D : Set (E m)} {hD : MeasurableSet D}
    (e : Fin N → sectionSpace hD) {C : ℝ} (hC : 0 < C)
    (h : ∀ f : sectionSpace hD, ∀ a : ℝ, 0 < a → (∫ x, |f.val x|) ≤ a →
      (∑ i, ⟪e i,f⟫_ℝ^2) ≤ C*a^2) :
    ∀ᵐ x, ∑ i, ((e i).val x)^2 ≤ C := by
  let v := IsUnifLocDoublingMeasure.vitaliFamily (volume : Measure (E m)) 1
  have hlim (i : Fin N) := v.ae_tendsto_average
    ((Lp.memLp (e i).val).locallyIntegrable (by norm_num))
  filter_upwards [ae_all_iff.mpr hlim] with x hx
  have ht : Tendsto (fun s => ∑ i, (⨍ y in s, (e i).val y)^2)
      (v.filterAt x) (𝓝 (∑ i, ((e i).val x)^2)) :=
    tendsto_finsetSum _ fun i _ => (hx i).pow 2
  refine le_of_tendsto ht ?_
  filter_upwards [v.eventually_filterAt_measurableSet x,v.eventually_measure_lt_top x]
    with s hs hf
  rcases (show 0 ≤ volume.real s from measureReal_nonneg).eq_or_lt with hz|ha
  · simp [setAverage_eq,← hz,hC.le]
  obtain ⟨f,hf',hinner⟩ := section_indicator_test hD hs hf.ne
  have hb := h f _ ha hf'
  simp_rw [hinner] at hb
  simp_rw [setAverage_eq,smul_eq_mul,mul_pow,← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans_eq ?_
  rw [mul_left_comm,← mul_pow,inv_mul_cancel₀ ha.ne',one_pow,mul_one]

end DrumProof.Grid.Frequency
