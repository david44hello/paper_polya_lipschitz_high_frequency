-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.FlatGeometry
public import DrumProof.LayerTrace
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

namespace Flat

/-- The trace on the exceptional set bounds the number of linear conditions
needed to control the restricted hemisphere in the wall norm. -/
theorem exception_rank (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {D S : Set (E m)} (hD : MeasurableSet D), volume D ≠ ⊤ →
      ∀ (hS : MeasurableSet S), volume S ≠ ⊤ → ∀ {t : ℝ}, 0 < t →
      ∃ (n : ℕ) (L : sectionSpace hS →ₗ[ℝ] (Fin n → ℝ)), (n : ℝ) ≤ C*vol D/t ∧
        ∀ v ∈ core hS, L v = 0 →
          ‖(sectionMetric hD).Q (hemisphere m ((sectionMetric hS).J v))‖^2 ≤
            t * wallControl (1/4) 0 v ^ 2 := by
  refine ⟨π*weyl (m+1)*2,mul_pos (mul_pos pi_pos (weyl_pos _)) zero_lt_two,?_⟩
  intro D S hD hf hS hf' t ht
  have hp : PlaneControl hD hf ⊤ (vol D) := by
    intro ξ _ F hF
    refine ⟨0,by simp,?_⟩
    rw [sub_zero,← components_total hD hf ξ]
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hF
    rcases hF with rfl | rfl
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · exact le_add_of_nonneg_left (sq_nonneg _)
  obtain ⟨n,hn,A,hA⟩ := (plane_trace hD hp).conditions (sqrt_pos.mpr ht)
  rw [sq_sqrt ht.le,← mul_assoc] at hn
  let P := (sectionMetric hD).Q.comp ((hemisphere m).comp (sectionMetric hS).J)
  refine ⟨n,A.comp P,(le_div_iff₀ ht).mpr hn,?_⟩
  intro v hv hz
  let x := (sectionMetric hS).J v
  have he : ‖P v‖^2 = ⟪root m x,fromLayer hD (P v)⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq]
    exact ((sectionMetric hD).adj (hemisphere m x) (P v)).trans
      (root_symm m (root m x) ((sectionMetric hD).J (P v)))
  change ‖P v‖^2 ≤ _
  rcases (norm_nonneg (P v)).eq_or_lt with hu | hu
  · rw [← hu,zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg ht.le (sq_nonneg _)
  have hb : ‖P v‖ ≤ ‖root m x‖*√t := by
    apply le_of_mul_le_mul_right _ hu
    rw [← sq,he,mul_assoc]
    exact (real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hA (P v) Submodule.mem_top hz) (norm_nonneg _))
  apply (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans
  rw [mul_pow,sq_sqrt ht.le,mul_comm]
  apply mul_le_mul_of_nonneg_left _ ht.le
  obtain ⟨u,hu',he'⟩ := hv
  change ‖root m (fourierEmbedding m v.val)‖^2 ≤ _
  rw [root_embedding _ (section_integrable hS hf' v),wall_control_sq (by norm_num),
    ← multiplier_congr he',← multiplier_congr he']
  exact (mass_low_le hu').trans (le_add_of_nonneg_right (wall_penalty_nonneg (by norm_num) _ _))

end Flat

end DrumProof.Grid.Frequency
