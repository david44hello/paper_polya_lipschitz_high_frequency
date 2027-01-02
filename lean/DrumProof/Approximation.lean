-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.TrialContinuity
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace Grid
variable {d n : ℕ} {U F A : Set (E d)} {M : ℝ}

/-- All nonzero directions remain negative if the unit sphere does. -/
theorem region_of_sphere (L : (Fin n → ℝ) →ₗ[ℝ] (E d → ℝ)) (hL : ∀ a, L a ∈ testFunctions F)
    (A : Set (E d)) (M : ℝ) (hs : Metric.sphere 0 1 ⊆ region L A M)
    {a : Fin n → ℝ} (ha : a ≠ 0) : a ∈ region L A M := by
  have hp := norm_pos_iff.mpr ha
  let r := ‖a‖⁻¹
  have hr : 0 < r := by unfold r; positivity
  have hu : r • a ∈ Metric.sphere (0 : Fin n → ℝ) 1 := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg hr.le]
    exact inv_mul_cancel₀ hp.ne'
  have hh := hs hu
  change energy (L (r • a)) < mass (L (r • a)) + M * ∫ x in A, (L (r • a) x)^2 at hh
  rw [map_smul,energy_mul (hL a)] at hh
  have hs' (μ : Measure (E d)) :
      (∫ x, ((r • L a) x)^2 ∂μ) = r^2 * ∫ x, (L a x)^2 ∂μ := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, integral_const_mul]
  unfold mass at hh
  rw [hs',hs',mul_left_comm M,← mul_add] at hh
  exact (mul_lt_mul_iff_right₀ (by positivity : 0 < r^2)).mp hh

theorem region_exhaustion (L : (Fin n → ℝ) →ₗ[ℝ] (E d → ℝ)) (hL : ∀ a, L a ∈ testFunctions F)
    (hM : 0 < M) (ho : IsOpen U) (hs : Metric.sphere 0 1 ⊆ region L U M) :
    ∃ Z : Set (E d), BoxUnion Z ∧ Z ⊆ U ∧ Metric.sphere 0 1 ⊆ region L Z M := by
  obtain ⟨ι,hne,hc,hl,Z,hZ,hmono,hcover⟩ := exhaustion ho
  have hm : Monotone (fun i => region L (Z i) M) := (region_mono L hL hM).comp hmono
  have hh : Metric.sphere 0 1 ⊆ ⋃ i, region L (Z i) M := by
    intro a ha
    have h := tendsto_setIntegral_of_monotone (fun i => (hZ i).1.measurableSet)
      hmono (test_square (hL a)).integrableOn
    rw [hcover] at h
    have h₁ := ((h.const_mul M).const_add (mass (L a))).eventually (lt_mem_nhds (hs ha))
    obtain ⟨i,hi⟩ := h₁.exists
    exact mem_iUnion.mpr ⟨i,hi⟩
  obtain ⟨i,hi⟩ := (isCompact_sphere (0 : Fin n → ℝ) 1).elim_directed_cover
    (fun i => region L (Z i) M) (fun _ => region_open L hL _ _) hh hm.directed_le
  exact ⟨Z i,(hZ i).2.1,(hZ i).2.2,hi⟩

theorem approximate_support (ho : IsOpen F) (hb : Bornology.IsBounded F)
    (hm : MeasurableSet A) (hM : 0 < M) {V : Submodule ℝ (E d → ℝ)} (hv : Negative F A M V)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ Z : Set (E d), BoxUnion Z ∧ vol Z ≤ vol (A ∩ F) + δ ∧ Negative F Z M V := by
  obtain ⟨hf,hV,hneg⟩ := hv
  have hfin : volume (A ∩ F) ≠ ⊤ := measure_ne_top_of_subset inter_subset_right hb.measure_lt_top.ne
  obtain ⟨O,hsub,hO,hof,ht⟩ := (hm.inter ho.measurableSet).exists_isOpen_sdiff_lt hfin
    (ENNReal.ofReal_pos.mpr hδ).ne'
  have hvol : vol O ≤ vol (A ∩ F) + δ := by
    have h := (ENNReal.toReal_mono ENNReal.ofReal_ne_top ht.le).trans_eq
      (ENNReal.toReal_ofReal hδ.le)
    change volume.real (O \ (A ∩ F)) ≤ δ at h
    rw [measureReal_sdiff hsub (hm.inter ho.measurableSet) hof.ne] at h
    exact (sub_le_iff_le_add'.mp h)
  let b := (Module.finBasis ℝ V).equivFun.symm
  let L := V.subtype.comp b.toLinearMap
  have hL (a) : L a ∈ testFunctions F := hV (b a).2
  have hs : Metric.sphere 0 1 ⊆ region L (O ∩ F) M := by
    apply Set.Subset.trans _ (region_mono L hL hM (show A ∩ F ⊆ O ∩ F from
      fun x hx => ⟨hsub hx,hx.2⟩))
    intro a ha
    apply hneg _ (b a).2
    intro hzero
    have h₀ : b a = b 0 := by rw [map_zero]; exact Subtype.ext hzero
    simp [b.injective h₀] at ha
  obtain ⟨Z,hz,hzO,hzs⟩ := region_exhaustion L hL hM (hO.inter ho) hs
  refine ⟨Z,hz,(measureReal_mono (hzO.trans inter_subset_left) hof.ne).trans hvol,hf,hV,?_⟩
  intro u hu hn
  obtain ⟨a,ha⟩ := b.surjective ⟨u,hu⟩
  have he : L a = u := congrArg Subtype.val ha
  have hne : a ≠ 0 := by rintro rfl; rw [map_zero] at he; exact hn he.symm
  rw [Set.inter_eq_left.mpr (hzO.trans inter_subset_right),← he]
  exact region_of_sphere L hL Z M hzs hne

theorem BoxPotential.extend {c C : ℝ} (hb : BoxPotential d c C) : PotentialAt d c C := by
  intro M hM
  obtain ⟨D,hD,h⟩ := hb M hM
  refine ⟨D,?_⟩
  intro F A ho hf hm _ e he V hfin hV hneg
  have ht : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hl := ((ht.const_add (vol (A ∩ F))).const_mul D).const_sub
    (c * axial F e 1 - C * transverse F e 1)
  rw [add_zero] at hl
  refine le_of_tendsto hl ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  obtain ⟨Z,hz,hvol,hn⟩ := approximate_support ho hf hm hM ⟨hfin,hV,hneg⟩ (show 0 < δ from hδ)
  exact le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left hvol hD) _) (h F Z ho hf hz e he V hn)

theorem potential_of_comparisons (h : Comparisons d) : Potential d := by
  obtain ⟨c,C,hc,hC,hb⟩ := to_box h
  exact ⟨c,C,hc,hC,hb.extend⟩

theorem directional_of_comparisons (hd : 2 ≤ d) (h : Comparisons d) : Directional d :=
  theorem_B1_1 hd (potential_of_comparisons h)

end Grid
end DrumProof
