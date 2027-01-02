-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.CoarseTail
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Metric
open scoped ENNReal

set_option autoImplicit false

/-- The reference index at the right endpoint is bounded by its average over
the preceding shifts. Taking both sets equal in the tail estimate leaves only
the cost of the unit tube. -/
theorem wallShiftIndex (m : ℕ) [NeZero m] :
    ∃ C : ℝ, 0 < C ∧ ∀ {D : Set (E m)} (hD : MeasurableSet D),
      volume D ≠ ⊤ → volume (tube D 1) ≠ ⊤ →
      ∀ {t : ℝ}, 0 < t → t ≤ 1 → ∀ L : sectionSpace hD → ℝ,
      (∀ v ∈ core hD, L v ≤ sectionForm (1/4) ∅ v) →
      ∃ n : ℕ, (n : ℝ) ≤ C * Barrier.logCost (m+3) t * vol (tube D 1) ∧
        Projection.IndexLE (core hD) L (rawOperator hD) (t^2) n := by
  obtain ⟨C,hC,hbound⟩ := coarseTail m
  refine ⟨C,hC,?_⟩
  intro D hD hf htube t ht ht' L hL
  have hs : 0 < t^2 := pow_pos ht _
  have hs' : t^2 ≤ 1 := pow_le_one₀ ht.le ht'
  let d := shifted (core hD) (sectionForm (1/4) ∅) (rawOperator hD)
  have he : ExactIndex (core hD) (sectionForm (1/4) ∅) (rawOperator hD) d :=
    exact_shifted (fun _ hr => ⟨_,index_finite hD hf (by norm_num) (by norm_num) ∅ hr⟩)
  refine ⟨d (t^2),?_,?_⟩
  · have hi : IntegrableOn (fun r => (d r : ℝ)) (Ioo 0 (t^2)) :=
      (index_integrable hD hf (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num) ∅).mono_set
        Ioo_subset_Ioi_self
    have hc : IntegrableOn (fun _ => (d (t^2) : ℝ)) (Ioo 0 (t^2)) :=
      integrableOn_const (by simp)
    have havg := setIntegral_mono_on hc hi measurableSet_Ioo fun r hr =>
      Nat.cast_le.mpr (he.mono raw_positive hr.1 hs hr.2.le)
    rw [setIntegral_const,volume_real_Ioo_of_le hs.le,sub_zero,smul_eq_mul] at havg
    rw [coarseTube_eq] at htube
    have htail := hbound hD hD Subset.rfl hf htube hs hs'
    rw [← coarseTube_eq,show D \ D = ∅ by simp,
      show vol (∅ : Set (E m)) = 0 by simp [vol],add_zero] at htail
    apply le_of_mul_le_mul_left _ hs
    refine havg.trans (htail.trans ?_)
    calc
      _ ≤ C * (t^2 * Barrier.logCost (m+3) t * vol (tube D 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Barrier.logCost_dominates (j := 2) (by norm_num)
            (m+3) t) hs.le) (vol_nonneg _)) hC.le
      _ = _ := by ring
  · intro V hfin hV hp
    apply (he _ hs _).mpr le_rfl V hfin hV
    exact fun v hv hn => (hp v hv hn).trans_le (hL v (hV hv))

end DrumProof.Grid.Frequency
