-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.GeomData
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency.Geom
open Set MeasureTheory Filter Metric
open scoped ENNReal InnerProductSpace Topology

set_option autoImplicit false

private theorem ae_inner_ne_zero {m : ℕ} {v : E m} (hv : v ≠ 0) :
    ∀ᵐ y ∂volume, ⟪y,v⟫_ℝ ≠ 0 := by
  let P := LinearMap.ker ((innerₗ (E m)).flip v)
  have hp : P ≠ ⊤ := by
    intro h
    have hm : v ∈ P := by rw [h]; exact Submodule.mem_top
    exact inner_self_ne_zero.mpr hv (show ⟪v,v⟫_ℝ = 0 from hm)
  rw [ae_iff]
  simp only [ne_eq,not_not]
  exact Measure.addHaar_submodule volume P hp

/-- Strips in a fixed ball have uniformly small volume when the normal is
bounded away from zero and the width tends to zero. -/
theorem plane_strip (m : ℕ) {R c a : ℝ} (hR : 0 < R) (hc : 0 < c) (ha : 0 < a) :
    ∃ s : ℝ, 0 < s ∧ ∀ v : E m, c ≤ ‖v‖ →
      vol (ball (0 : E m) R ∩ {y | |⟪y,v⟫_ℝ| ≤ s}) < a := by
  by_contra! hn
  let s (i : ℕ) := R * (1 / ((i : ℝ) + 1))
  have hs : Tendsto s atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul R
  choose v hv hbad using fun i : ℕ => hn (s i) (by unfold s; positivity)
  have hvp (i : ℕ) : 0 < ‖v i‖ := hc.trans_le (hv i)
  let u (i : ℕ) := (c / ‖v i‖) • v i
  have hu (i : ℕ) : u i ∈ sphere (0 : E m) c := by
    rw [mem_sphere,dist_zero_right]
    simp only [u,norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hc (hvp i)),
      div_mul_cancel₀ _ (hvp i).ne']
  obtain ⟨w,hw,φ,hφ,hl⟩ := (isCompact_sphere (0 : E m) c).tendsto_subseq hu
  rw [mem_sphere,dist_zero_right] at hw
  have hw' : w ≠ 0 := norm_pos_iff.mp (hw.symm ▸ hc)
  let A (i : ℕ) := ball (0 : E m) R ∩ {y | |⟪y,v (φ i)⟫_ℝ| ≤ s (φ i)}
  have hm (i : ℕ) : MeasurableSet (A i) := by
    refine measurableSet_ball.inter ?_
    exact (isClosed_le (show Continuous (fun y => |⟪y,v (φ i)⟫_ℝ|) by fun_prop)
      continuous_const).measurableSet
  have hz : Tendsto (fun i => volume (A i)) atTop (𝓝 (volume (∅ : Set (E m)))) := by
    refine tendsto_measure_of_ae_tendsto_indicator atTop MeasurableSet.empty hm
      measurableSet_ball measure_ball_lt_top.ne (Eventually.of_forall fun _ => inter_subset_left) ?_
    filter_upwards [ae_inner_ne_zero hw'] with y hy
    have ht : Tendsto (fun i => |⟪y,u (φ i)⟫_ℝ|) atTop (𝓝 |⟪y,w⟫_ℝ|) :=
      ((continuous_const.inner continuous_id).abs.tendsto w).comp hl
    filter_upwards [(hs.comp hφ.tendsto_atTop).eventually_lt ht (abs_pos.mpr hy)] with i hi
    refine iff_of_false (fun h => hi.not_ge ?_) (notMem_empty _)
    change |⟪y,(c / ‖v (φ i)‖) • v (φ i)⟫_ℝ| ≤ s (φ i)
    rw [real_inner_smul_right,abs_mul,abs_of_pos (div_pos hc (hvp _))]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (div_le_one_of_le₀ (hv (φ i)) (hvp _).le)).trans h.2
  rw [measure_empty] at hz
  have ht : Tendsto (fun i => vol (A i)) atTop (𝓝 0) := by
    rw [← ENNReal.toReal_zero]
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hz
  obtain ⟨i,hi⟩ := (ht.eventually (gt_mem_nhds ha)).exists
  exact hi.not_ge (hbad (φ i))

/-- In transverse coordinates the normal is represented by its orthogonal projection. -/
theorem projected {d : ℕ} {e : E d} (he : ‖e‖ = 1) (f : Frame e) (n : E d) :
    ∃ v : E (d-1), ‖v‖ = ‖proj e n‖ ∧ ∀ y, ⟪f.trans y,n⟫_ℝ = ⟪y,v⟫_ℝ := by
  obtain ⟨v,hv⟩ := f.onto (proj e n) (by simp [proj,inner_sub_left,real_inner_smul_left,he])
  refine ⟨v,by rw [← hv,f.trans.norm_map],fun y => ?_⟩
  rw [← f.trans.inner_map_map y v,hv,proj,inner_sub_right,real_inner_smul_right,
    f.orthogonal,mul_zero,sub_zero]

end DrumProof.Grid.Frequency.Geom
