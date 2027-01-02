-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.FlatGeometry
public import DrumProof.RealRepresentative

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory
open scoped ENNReal InnerProductSpace ComplexConjugate

set_option autoImplicit false

namespace Flat

variable {m : ℕ} {S : Set (E m)}

/-- Masking the physical output gives the adjoint restriction to the section. -/
theorem output_eq (hS : MeasurableSet S) (x : FourierSpace m) :
    Boundary.output hS x = ((sectionMetric hS).Q (hemisphere m x)).val := by
  rw [Boundary.output,← section_real]
  apply congrArg Subtype.val
  apply ext_inner_right ℝ
  intro v
  rw [(sectionMetric hS).adj,(sectionMetric hS).adj]
  change ⟪fourierEmbedding m _,fourierEmbedding m v.val⟫_ℝ = _
  rw [(fourierEmbedding m).inner_map_map]
  exact ContinuousLinearMap.adjoint_inner_left (fourierEmbedding m).toContinuousLinearMap
    v.val (hemisphere m x)

/-- The exterior output and the compressed operator split the full multiplier energy. -/
theorem exterior_identity (hS : MeasurableSet S) (hf : volume S ≠ ⊤) (v : sectionSpace hS) :
    ‖Boundary.output hS.compl ((sectionMetric hS).J v)‖^2 + ‖rawOperator hS v‖^2 =
      multiplier square v.val := by
  let x := (sectionMetric hS).J v
  have hi := section_integrable hS hf v
  have hr : Reality (hemisphere m x) := by
    have hx : Reality x := real_transform v.val hi
    have he : ∀ᵐ ξ, hemisphere m x ξ = f (kin ξ) • x ξ := free_ae (hS := hS) x
    have hn : ∀ᵐ ξ, hemisphere m x (-ξ) = f (kin (-ξ)) • x (-ξ) :=
      (Measure.measurePreserving_neg (volume : Measure (E m))).quasiMeasurePreserving.ae he
    filter_upwards [hn,he,hx] with ξ h₁ h₂ h₃
    rw [h₁,h₂,h₃,show kin (-ξ) = kin ξ by simp [kin]]
    simp [Complex.real_smul]
  obtain ⟨u,hu⟩ := reality_rep hr
  rw [output_eq,← free_sq v hi]
  change ‖((sectionMetric hS.compl).Q (hemisphere m x)).val‖^2 +
    ‖(sectionMetric hS).Q (hemisphere m x)‖^2 = ‖hemisphere m x‖^2
  rw [← hu,section_real,← (fourierEmbedding m).norm_map (mask hS.compl u),
    ← residual_real hS u,residual_sq,sub_add_cancel]

end Flat

end DrumProof.Grid.Frequency
