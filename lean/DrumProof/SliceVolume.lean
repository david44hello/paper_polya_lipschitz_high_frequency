-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.AllFrequencies
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace Slice
open Grid
variable {d m : ℕ} {U : Set (E d)} {e : E d} {f : Frame e}

theorem open_section (ho : IsOpen U) (f : Frame e) (t : ℝ) : IsOpen (sectionAt U f t) :=
  ho.preimage (f.continuous_point.comp (continuous_const.prodMk continuous_id))

theorem section_volume (hU : Drum U) (he : ‖e‖ = 1) (f : Frame e) :
    Integrable (fun t => vol (sectionAt U f t)) ∧
      (∫ t, vol (sectionAt U f t)) = vol U ∧
      ∀ᵐ t : ℝ, volume (sectionAt U f t) ≠ ⊤ := by
  let A := f.point ⁻¹' U
  have hm : MeasurableSet A := (hU.1.preimage f.continuous_point).measurableSet
  have heq : (volume.prod volume) A = volume U :=
    (f.measure_preserving he).measure_preimage hU.1.measurableSet.nullMeasurableSet
  have hf : (volume.prod volume) A ≠ ⊤ := heq.trans_ne hU.2.2
  have hint : Integrable (A.indicator (1 : ℝ × E (d-1) → ℝ)) (volume.prod volume) :=
    (integrableOn_const hf (C := (1:ℝ))).integrable_indicator hm
  have hslice (t : ℝ) : (∫ y, A.indicator (1 : ℝ × E (d-1) → ℝ) (t,y)) =
      vol (sectionAt U f t) := by
    change (∫ y, (sectionAt U f t).indicator (1 : E (d-1) → ℝ) y) = _
    exact integral_indicator_one (open_section hU.1 f t).measurableSet
  have hh := hint.integral_prod_left
  have hi := integral_prod _ hint
  simp_rw [hslice] at hh hi
  refine ⟨hh,?_,(Measure.ae_measure_lt_top hm hf).mono fun t ht => ht.ne⟩
  rw [← hi, integral_indicator_one hm, Measure.real, heq]; rfl

theorem section_ball (he : ‖e‖ = 1) (f : Frame e) {k : ℝ} (hk : 0 < k) (t : ℝ) :
    sectionAt (Metric.ball 0 k) f t =
      Metric.ball (0 : E (d-1)) (Real.sqrt (k^2 - t^2)) := by
  ext y
  change t • e + f.trans y ∈ Metric.ball (0 : E d) k ↔ _
  rw [Metric.mem_ball,Metric.mem_ball,dist_zero_right,dist_zero_right,
    ← sq_lt_sq₀ (norm_nonneg _) hk.le, norm_add_sq_real, norm_smul,Real.norm_eq_abs,
    he,mul_one,sq_abs,real_inner_smul_left,real_inner_comm (f.trans y),
    f.orthogonal,mul_zero,mul_zero,add_zero,f.trans.norm_map,
    Real.lt_sqrt (norm_nonneg _)]
  constructor <;> intro h <;> linarith

theorem ball_volume (hm : 1 ≤ m) {r : ℝ} (hr : 0 ≤ r) :
    vol (Metric.ball (0 : E m) r) = vol (Metric.ball (0 : E m) 1) * r^m := by
  let : NeZero m := ⟨by omega⟩
  simp [vol, EuclideanSpace.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr,mul_comm]

/-- The cross-sectional Weyl coefficient, integrated along one coordinate. -/
theorem integrate_weyl (hm : 1 ≤ m) {k : ℝ} (hk : 0 < k) :
    Integrable (fun t : ℝ => weyl m * Real.sqrt (k^2-t^2)^m) ∧
    (∫ t : ℝ, weyl m * Real.sqrt (k^2-t^2)^m) = 2 * Real.pi * weyl (m+1) * k^(m+1) := by
  let e : E (m+1) := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  obtain ⟨f⟩ := Frame.exists_frame (by omega : 1 ≤ m+1) he
  have hb : Drum (Metric.ball (0 : E (m+1)) k) :=
    ⟨Metric.isOpen_ball,Metric.nonempty_ball.mpr hk,measure_ball_lt_top.ne⟩
  obtain ⟨hi,hv,_⟩ := section_volume hb he f
  have hs (t : ℝ) : weyl m * Real.sqrt (k^2-t^2)^m =
      ((2*Real.pi)^m)⁻¹ * vol (sectionAt (Metric.ball 0 k) f t) := by
    rw [section_ball he f hk, ball_volume hm (Real.sqrt_nonneg _),weyl]
    ring
  simp_rw [hs]
  refine ⟨hi.const_mul _,?_⟩
  rw [integral_const_mul,hv,ball_volume (by omega : 1 ≤ m+1) hk.le,weyl,pow_succ (2*Real.pi)]
  field_simp

end Slice
end DrumProof
