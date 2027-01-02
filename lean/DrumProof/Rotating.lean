-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.Profile
public import Mathlib.MeasureTheory.Measure.ContinuousPreimage
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof
open MeasureTheory Set Filter
open scoped symmDiff ENNReal InnerProductSpace Topology

namespace Planar
open Submodule
variable {d : ℕ} {e a : E d} {U : Set (E d)}

def turn (e a : E d) : E d ≃ₗᵢ[ℝ] E d := (ℝ ∙ (e + a)).reflection

theorem turn_axis (he : ‖e‖ = 1) (ha : ‖a‖ = 1) : turn e a e = a := by
  have h := reflection_sub (v := e) (w := -a) (by rw [norm_neg,he,ha])
  rw [sub_neg_eq_add,reflection_orthogonal_apply,neg_inj] at h
  exact h

def turnMap (e a : E d) : C(E d,E d) := ⟨turn e a,(turn e a).continuous⟩

theorem turn_continuous (he : ‖e‖ = 1) : ContinuousAt (turnMap e) e := by
  let S := {a : E d | e+a ≠ 0}
  have hc : ContinuousOn (turnMap e) S := by
    apply ContinuousMap.continuousOn_of_continuousOn_uncurry
    intro p hp
    have hz : e+p.1 ≠ 0 := hp.1
    change ContinuousWithinAt (fun q : E d × E d => (ℝ ∙ (e + q.1)).reflection q.2)
      (S ×ˢ univ) p
    simp_rw [Submodule.reflection_singleton_apply]
    apply ContinuousAt.continuousWithinAt
    have hn : ‖e+p.1‖^2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hz)
    change ContinuousAt (fun q : E d × E d =>
      (2:ℕ) • (⟪e + q.1,q.2⟫_ℝ / (‖e+q.1‖^2)) • (e+q.1) - q.2) p
    fun_prop (disch := assumption)
  have ho : IsOpen S := isOpen_ne_fun (continuous_const.add continuous_id) continuous_const
  have hn : e ≠ 0 := norm_ne_zero_iff.mp (by simp [he])
  have hx : e ∈ S := by
    change e+e ≠ 0
    rw [← two_smul ℝ]
    exact smul_ne_zero two_ne_zero hn
  exact hc.continuousAt (ho.mem_nhds hx)

theorem rotated_convergence (hU : Drum U) (he : ‖e‖ = 1)
    {a : ℕ → E d} (ha : Tendsto a atTop (𝓝 e)) :
    Tendsto (fun i => volume (((turn e (a i)) ⁻¹' U) ∆ ((turn e e) ⁻¹' U))) atTop (𝓝 0) := by
  have hm (v : E d) : MeasurePreserving (turnMap e v) volume volume := (turn e v).measurePreserving
  have hx : Tendsto (fun i => turnMap e (a i)) atTop (𝓝 (turnMap e e)) :=
    (turn_continuous he).tendsto.comp ha
  have h := tendsto_measure_symmDiff_preimage_nhds_zero (s := U) hx
    (Eventually.of_forall fun i => hm (a i)) (hm e) hU.1.measurableSet.nullMeasurableSet hU.2.2
  have heq (v : E d) : (turnMap e v : E d → E d) = (turn e v : E d → E d) := rfl
  simp only [heq] at h
  exact h

theorem drum_preimage (hU : Drum U) (O : E d ≃ₗᵢ[ℝ] E d) : Drum (O ⁻¹' U) := by
  refine ⟨hU.1.preimage O.continuous,hU.2.1.preimage O.surjective,?_⟩
  rw [O.measurePreserving.measure_preimage hU.1.measurableSet.nullMeasurableSet]
  exact hU.2.2

theorem rate_rotate (O : E d ≃ₗᵢ[ℝ] E d) (U : Set (E d)) (e : E d) (L k : ℝ) :
    countRate (O ⁻¹' U) e L k = countRate U (O e) L k := by
  have hset : stretch U (O e) L = O '' stretch (O ⁻¹' U) e L := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨w,rfl⟩ := O.surjective x
      refine ⟨_,⟨w,hx,rfl⟩,?_⟩
      simp [O.inner_map_map]
    rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩
    exact ⟨O w,hw,by simp [O.inner_map_map]⟩
  rw [countRate,countRate,hset]
  simp [count,eigenvalue_orthogonal]

end Planar
end DrumProof
