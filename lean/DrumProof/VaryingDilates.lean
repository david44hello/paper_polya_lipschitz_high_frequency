-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.AllFrequencies

@[expose] public noncomputable section
namespace DrumProof
open MeasureTheory Set Filter
open scoped symmDiff ENNReal Topology

namespace Slice
variable {d : ℕ}

/-- Positive dilations vary continuously in measure, even when the drum varies. -/
theorem varying_dilates {U : Set (E d)} (hU : Drum U) {A : ℕ → Set (E d)}
    (ha : ∀ i, Drum (A i)) (hA : Tendsto (fun i => volume (A i ∆ U)) atTop (𝓝 0))
    {k : ℝ} (hk : 0 < k) {r : ℕ → ℝ} (hr : ∀ i, 0 < r i) (h : Tendsto r atTop (𝓝 k)) :
    Tendsto (fun i => volume (dilateSet (r i) (A i) ∆ dilateSet k U)) atTop (𝓝 0) := by
  have hmove : Tendsto (fun i => volume (dilateSet (r i) (A i) ∆ dilateSet (r i) U))
      atTop (𝓝 0) := by
    have heq (i : ℕ) : volume (dilateSet (r i) (A i) ∆ dilateSet (r i) U) =
        ENNReal.ofReal (r i ^ d * vol (A i ∆ U)) := by
      rw [← vol_dilateSet (hr i)]
      exact (ENNReal.ofReal_toReal (measure_symmDiff_ne_top
        ((ha i).dilate (hr i)).2.2 (hU.dilate (hr i)).2.2)).symm
    have hv := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hA
    rw [ENNReal.toReal_zero] at hv
    simp_rw [heq]
    simpa only [vol,Function.comp_apply,mul_zero,ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal ((h.pow d).mul hv)
  have hvol : Tendsto (fun i => volume (dilateSet (r i) U)) atTop
      (𝓝 (volume (dilateSet k U))) := by
    have heq (t : ℝ) (ht : 0 < t) :
        volume (dilateSet t U) = ENNReal.ofReal (t ^ d * vol U) := by
      rw [← vol_dilateSet ht,vol,ENNReal.ofReal_toReal (hU.dilate ht).2.2]
    simp_rw [fun i => heq (r i) (hr i),heq k hk]
    exact ENNReal.tendsto_ofReal ((h.pow d).mul_const _)
  have hfixed : Tendsto (fun i => volume (dilateSet (r i) U ∆ dilateSet k U))
      atTop (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    -- A compact subset of the limiting drum stays inside all sufficiently close dilates.
    have hV := hU.dilate hk
    obtain ⟨K,hKV,hK,hsmall⟩ := hV.1.measurableSet.exists_isCompact_lt_add hV.2.2
      (show ε / 2 ≠ 0 by simp [hε.ne'])
    have hfin := measure_ne_top_of_subset hKV hV.2.2
    have hm := hK.measurableSet.nullMeasurableSet (μ := volume)
    let F : C(ℝ × E d,E d) := ⟨fun p => p.1 • p.2, continuous_fst.smul continuous_snd⟩
    have ht := (F.curry.continuous.tendsto k⁻¹).comp (h.inv₀ hk.ne')
    have hs : ∀ᶠ i in atTop, K ⊆ dilateSet (r i) U :=
      ContinuousMap.tendsto_nhds_compactOpen.mp ht K hK U hU.1 hKV
    filter_upwards [hs,hvol.eventually (gt_mem_nhds hsmall)] with i hi hle
    refine (measure_symmDiff_le _ K _).trans ?_
    rw [symmDiff_of_ge hi,symmDiff_of_le hKV,← ENNReal.add_halves ε]
    exact add_le_add (measure_sdiff_lt_of_lt_add hm hi hfin hle).le
      (measure_sdiff_lt_of_lt_add hm hKV hfin hsmall).le
  have hsum := hmove.add hfixed
  rw [zero_add] at hsum
  exact tendsto_const_nhds.squeeze hsum (fun _ => bot_le) fun i =>
    measure_symmDiff_le _ (dilateSet (r i) U) _

/-- At zero scale the inverse preimage is either empty or universal. This is the
exact extra condition for commuting it with the image under the stretch. -/
theorem stretch_dilate_comm_iff (U : Set (E d)) (e : E d) (L k : ℝ) :
    stretch (dilateSet k U) e L = dilateSet k (stretch U e L) ↔
      (k = 0 → 0 ∈ stretch U e L → 0 ∈ U ∧ Function.Surjective (dilation e L)) := by
  change dilation e L '' dilateSet k U = dilateSet k (dilation e L '' U) ↔ _
  constructor
  · intro heq hk hzero
    subst k
    have hall (y : E d) : y ∈ dilation e L '' dilateSet 0 U := by
      rw [heq]
      change (0 : ℝ)⁻¹ • y ∈ stretch U e L
      simpa using hzero
    obtain ⟨x,hx,_⟩ := hall 0
    refine ⟨by simpa [dilateSet] using hx,fun y => ?_⟩
    obtain ⟨z,_,hz⟩ := hall y
    exact ⟨z,hz⟩
  · intro hs
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨k⁻¹ • x,hx,map_smul (dilation e L) _ _⟩
    intro hy
    change k⁻¹ • y ∈ dilation e L '' U at hy
    by_cases hk : k = 0
    · subst k
      rw [inv_zero,zero_smul] at hy
      obtain ⟨hzero,hsurj⟩ := hs rfl hy
      obtain ⟨x,hx⟩ := hsurj y
      exact ⟨x,by simpa [dilateSet] using hzero,hx⟩
    obtain ⟨x,hx,hxy⟩ := hy
    refine ⟨k • x,?_,?_⟩
    · change k⁻¹ • k • x ∈ U
      rwa [inv_smul_smul₀ hk]
    rw [map_smul,hxy,smul_inv_smul₀ hk]

theorem stretch_dilate_comm (U : Set (E d)) (e : E d) (L k : ℝ) (hk : k ≠ 0) :
    stretch (dilateSet k U) e L = dilateSet k (stretch U e L) :=
  (stretch_dilate_comm_iff U e L k).2 fun h => (hk h).elim

end Slice
end DrumProof
