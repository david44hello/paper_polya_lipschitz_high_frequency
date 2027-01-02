-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.GeomLines
public import DrumProof.GeomBorel
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Module
open scoped ENNReal InnerProductSpace FourierTransform Topology

set_option autoImplicit false

namespace Geom

theorem Surface.ae_vertical {d : ℕ} {U : Set (E d)} {C : ℝ} {μ : Measure (E d)} [IsFiniteMeasure μ]
    {n : E d → E d} (h : Surface U C μ n) (ho : IsOpen U) {e : E d} (he : ‖e‖ = 1) (f : Frame e) :
    ∀ᵐ p ∂μ, weightAt n e p ≠ 0 → Vertical U f μ (chart f he p).1 := by
  obtain ⟨σ,hl⟩ := h.lines e he f
  obtain ⟨B,hsub,hB,hnull⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp (hl.vertical ho))
  let A := B ×ˢ (univ : Set (E (d-1)))
  have ha : MeasurableSet A := hB.prod MeasurableSet.univ
  obtain ⟨ν,hs,hc⟩ := h.coarea e he f
  have hw := weight_integrable (μ := μ) h.normal h.unit he
  have hi := hw.indicator (ha.preimage (chart_cont f he).measurable)
  have hz : (chart f he ⁻¹' A).indicator (weightAt n e) =ᵐ[μ] 0 := by
    refine (integral_eq_zero_iff_of_nonneg ?_ hi).mp ?_
    · exact indicator_nonneg fun _ _ => norm_nonneg _
    rw [← hc.borel hs hw ha]
    apply integral_eq_zero_of_ae
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with x hx
    simp only [portion, A, mk_preimage_prod_right_eq_empty hx, measureReal_empty, Pi.zero_apply]
  filter_upwards [hz] with p hp
  intro hne
  by_contra hbad
  have hpA : p ∈ chart f he ⁻¹' A := ⟨hsub hbad,mem_univ _⟩
  rw [indicator_of_mem hpA] at hp
  exact hne hp

end Geom

end DrumProof.Grid.Frequency
