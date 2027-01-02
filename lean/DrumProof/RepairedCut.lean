-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.SliceMatching
public import DrumProof.PhysicalTransfer
public import DrumProof.SlabReduction
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Mask
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

open ProjectionLoss Frequency

/-- The compression drops out on the contained trace space. The common
regularization adds exactly the same form on both sides. -/
theorem repaired_pair {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (U : Submodule ℝ Y) [FiniteDimensional ℝ U] (M : Y →ₗ[ℝ] Y) (ρ : ℝ) (v w : U) :
    ⟪repaired U M ρ v,w⟫_ℝ = ⟪M v.val,w.val⟫_ℝ + ρ * ⟪v.val,w.val⟫_ℝ := by
  change ⟪(repaired U M ρ v).val,w.val⟫_ℝ = _
  rw [coe_repaired_apply,inner_add_left,real_inner_smul_left,
    U.inner_starProjection_left_eq_right,U.starProjection_eq_self_iff.mpr w.property]

namespace PhysicalSlice

variable {d : ℕ} [NeZero (d-1)] {F : Set (E d)} {e : E d} {f : Frame e}
    {I : Index d → Set ℝ} {H α ε q r γ l z s x y p p' : ℝ}
    {V : Submodule ℝ (E d → ℝ)}
    (a : Prototype d α H γ ε q r)
    (w : PhysicalSlice F f I H α l z x p V) (b : PhysicalSlice F f I H α z s y p' V)

/-- The metric matching survives independent finite enlargements of both
spaces, provided the shift is common and both retain their nodal spans. -/
theorem repaired_match
    (hi : Activation F f H α I) (hx : x ∈ Ioo l z) (hy : y ∈ Ioo z s)
    (hc : ∀ t ∈ Ioo l z, ∀ i, x ∈ I i ↔ t ∈ I i)
    (hd : ∀ t ∈ Ioo z s, ∀ i, y ∈ I i ↔ t ∈ I i)
    (hv : V ≤ testFunctions F) (ρ : ℝ)
    {U : Submodule ℝ (sectionSpace
      (enlarged_open (f := f) (H := H) (t := x) w.b.openSet).measurableSet)}
    {W : Submodule ℝ (sectionSpace
      (enlarged_open (f := f) (H := H) (t := y) b.b.openSet).measurableSet)}
    [FiniteDimensional ℝ U] [FiniteDimensional ℝ W]
    (hu : w.nodes ≤ U) (hw : b.nodes ≤ W) (v v' : V) :
    let r₁ := fun t => (⟨w.R t,hu (w.right (LinearMap.mem_range_self _ _))⟩ : U)
    let r₂ := fun t => (⟨b.L t,hw (b.left (LinearMap.mem_range_self _ _))⟩ : W)
    ⟪repaired U ((physical a w).metric ε) ρ (r₁ v),r₁ v'⟫_ℝ =
      ⟪repaired W ((physical a b).metric ε) ρ (r₂ v),r₂ v'⟫_ℝ := by
  intro r₁ r₂
  have he (t : V) : (w.R t).val = (b.L t).val :=
    Lp.ext ((w.rightTrace t).symm.trans (b.leftTrace t))
  rw [repaired_pair,repaired_pair]
  exact congrArg₂ (· + ·) (metric_match a w b hi hx hy hc hd hv v v')
    (congrArg (ρ * ·) (congrArg₂ (fun u u' : RealSpace (d-1) => ⟪u,u'⟫_ℝ) (he v) (he v')))

end PhysicalSlice

theorem directional_of_paths {d : ℕ} [NeZero (d-1)] (hd : 2 ≤ d)
    (hl : SlabConstruction d) (hp : PathComparison d) :
    Potential d ∧ Directional d :=
  directional_of_constructions hd hl (sections_of_paths hd hp)

end DrumProof.Grid.Mask
