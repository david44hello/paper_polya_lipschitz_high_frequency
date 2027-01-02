-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.SlabShape
public import DrumProof.ShadowBody
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.LongSlab
open Set MeasureTheory Grid
open scoped ENNReal

def stripEnds (l u w : ℝ) := Ioo l u \ Ioo (l+w) (u-w)

def sectionBudget {d : ℕ} (U : Set (E d)) {e : E d} (f : Frame e)
    (l u w b δ M Q x : ℝ) :=
  Real.pi * weyl d * vol (sectionAt U f x) - b * surface (sectionAt U f x) +
    (Ioo l u).indicator (fun _ => δ*Q) x + (stripEnds l u w).indicator (fun _ => M*Q) x

/-- Integrate the section budget, charging at most twice the strip width
even when the two end strips overlap. -/
theorem slab_integral {d : ℕ} {U : Set (E d)} {e : E d} {l u w b δ M Q : ℝ}
    (h : ProjectionFormulas d) (hU : Body U) (he : ‖e‖ = 1) (f : Frame e)
    (heq : heights U f = Ioo l u) (hl : l < u) (hw : 0 ≤ w) (hb : 0 ≤ b)
    (hM : 0 ≤ M) (hQ : 0 ≤ Q) :
    let q := sectionBudget U f l u w b δ M Q
    Integrable q ∧ (∀ x ∉ Ioc l u, 0 ≤ q x) ∧
      (∫ x, q x) ≤ Real.pi * weyl d * vol U - b * (surface U - 2 * vol (shadow U f)) +
        (u-l)*(δ*Q) + 2*w*(M*Q) := by
  obtain ⟨hi,hvol,_⟩ := Slice.section_volume hU.drum he f
  have hv := hi.const_mul (Real.pi * weyl d)
  have hs := (h U hU e he f).1.const_mul b
  have hfin : volume (Ioo l u) ≠ ⊤ := by simp
  have hm : MeasurableSet (stripEnds l u w) := measurableSet_Ioo.diff measurableSet_Ioo
  have hδ := (integrableOn_const hfin (C := δ*Q)).integrable_indicator measurableSet_Ioo
  have hf : volume (stripEnds l u w) ≠ ⊤ := measure_ne_top_of_subset sdiff_subset hfin
  have hend := (integrableOn_const hf (C := M*Q)).integrable_indicator hm
  have hbase := (hv.sub' hs).fun_add hδ
  intro q
  refine ⟨hbase.add hend,?_,?_⟩
  · intro x hx
    have hout : x ∉ Ioo l u := fun h => hx (Ioo_subset_Ioc_self h)
    have hstrip : x ∉ stripEnds l u w := fun h => hout h.1
    have hempty : sectionAt U f x = ∅ := by
      rw [← heq] at hout
      exact not_nonempty_iff_eq_empty.mp hout
    simp [q,sectionBudget,indicator_of_notMem hout,indicator_of_notMem hstrip,hempty,vol,surface]
  · have hlen : volume.real (stripEnds l u w) ≤ 2*w := by
      have hsub : Ioo (l+w) (u-w) ⊆ Ioo l u :=
        Ioo_subset_Ioo (le_add_of_nonneg_right hw) (sub_le_self _ hw)
      rw [stripEnds,measureReal_sdiff hsub measurableSet_Ioo hfin,
        Real.volume_real_Ioo_of_le hl.le,Real.volume_real_Ioo]
      linarith only [le_max_left (u-w-(l+w)) (0:ℝ)]
    unfold q sectionBudget
    rw [integral_add hbase hend,integral_add (hv.sub' hs) hδ,
      integral_sub hv hs,integral_const_mul,integral_const_mul,hvol,
      integral_indicator_const _ measurableSet_Ioo,integral_indicator_const _ hm,
      Real.volume_real_Ioo_of_le hl.le,smul_eq_mul,smul_eq_mul]
    exact add_le_add (add_le_add_left
      (sub_le_sub_left (mul_le_mul_of_nonneg_left (area_lower h hU he f) hb) _) _)
      (mul_le_mul_of_nonneg_right hlen (mul_nonneg hM hQ))

end DrumProof.LongSlab
