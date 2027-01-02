-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.RepairedCut
public import DrumProof.WindowSum
import Mathlib.Tactic

set_option autoImplicit false

@[expose] public noncomputable section
namespace DrumProof.Grid.Mask.Partition
open Set MeasureTheory Real Filter Metric
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

open ProjectionLoss Frequency PhysicalSlice

variable {d : ℕ} {F : Set (E d)} {e : E d} {f : Frame e}
    {I : Index d → Set ℝ} {H α ε q r γ : ℝ} {V : Submodule ℝ (E d → ℝ)}
    {p : ℝ → ℝ} {x : ℕ → ℝ} (w : Partition F f I H α p V) (v : w.Slices x)

private theorem trace_zero {t : ℝ} {u : E d → ℝ} {b : RealSpace (d-1)}
    (hu : u ∈ testFunctions F) (ht : ¬ (sectionAt F f t).Nonempty)
    (hb : sectionFn f u t =ᵐ[volume] b) : b = 0 := by
  rw [empty_section f hu ht] at hb
  exact Lp.ext (hb.symm.trans (Lp.coeFn_zero ℝ 2 volume).symm)

theorem left_zero (hv : V ≤ testFunctions F) (j : Fin w.n) (hj : j.val = 0) (z : V) :
    (v j).L z = 0 := by
  have ht : ¬ (sectionAt F f (w.a j)).Nonempty := by
    rw [hj]
    exact fun h => lt_irrefl _ (w.domain _ h).1
  exact Subtype.ext (trace_zero (hv z.property) ht ((v j).leftTrace z))

theorem right_zero (hv : V ≤ testFunctions F) (j : Fin w.n) (hj : j.val+1 = w.n) (z : V) :
    (v j).R z = 0 := by
  have ht : ¬ (sectionAt F f (w.a (j.val+1))).Nonempty := by
    rw [hj]
    exact fun h => lt_irrefl _ (w.domain _ h).2
  exact Subtype.ext (trace_zero (hv z.property) ht ((v j).rightTrace z))

variable [NeZero (d-1)] (a : Prototype d α H γ ε q r)

private theorem neighboring_match {l t t' s y y' c c' : ℝ}
    (b : PhysicalSlice F f I H α l t y c V) (b' : PhysicalSlice F f I H α t' s y' c' V)
    (hi : Activation F f H α I) (hy : y ∈ Ioo l t) (hy' : y' ∈ Ioo t' s)
    (hc : ∀ u ∈ Ioo l t, ∀ i, y ∈ I i ↔ u ∈ I i)
    (hc' : ∀ u ∈ Ioo t' s, ∀ i, y' ∈ I i ↔ u ∈ I i)
    (hv : V ≤ testFunctions F) (ht : t = t') (ρ : ℝ)
    {U : Submodule ℝ (sectionSpace
      (enlarged_open (f := f) (H := H) (t := y) b.b.openSet).measurableSet)}
    {W : Submodule ℝ (sectionSpace
      (enlarged_open (f := f) (H := H) (t := y') b'.b.openSet).measurableSet)}
    [FiniteDimensional ℝ U] [FiniteDimensional ℝ W]
    (hu : b.nodes ≤ U) (hw : b'.nodes ≤ W) (z z' : V) :
    let r₁ := fun u => (⟨b.R u,hu (b.right (LinearMap.mem_range_self _ _))⟩ : U)
    let r₂ := fun u => (⟨b'.L u,hw (b'.left (LinearMap.mem_range_self _ _))⟩ : W)
    ⟪repaired U ((physical a b).metric ε) ρ (r₁ z),r₁ z'⟫_ℝ =
      ⟪repaired W ((physical a b').metric ε) ρ (r₂ z),r₂ z'⟫_ℝ := by
  subst t'
  exact repaired_match a b b' hi hy hy' hc hc' hv ρ hu hw z z'

/-- Repaired trace pairings agree across a cut for any two finite spaces
containing the respective nodal spans. -/
theorem adjacent_match (hi : Activation F f H α I) (hx : w.Admissible x)
    (hv : V ≤ testFunctions F) (j i : Fin w.n) (hji : j.val+1 = i.val) (ρ : ℝ)
    {U : Submodule ℝ (sectionSpace
      (enlarged_open (f := f) (H := H) (t := x j) (v j).b.openSet).measurableSet)}
    {W : Submodule ℝ (sectionSpace
      (enlarged_open (f := f) (H := H) (t := x i) (v i).b.openSet).measurableSet)}
    [FiniteDimensional ℝ U] [FiniteDimensional ℝ W]
    (hu : (v j).nodes ≤ U) (hw : (v i).nodes ≤ W) (z z' : V) :
    let r₁ := fun u => (⟨(v j).R u,hu ((v j).right (LinearMap.mem_range_self _ _))⟩ : U)
    let r₂ := fun u => (⟨(v i).L u,hw ((v i).left (LinearMap.mem_range_self _ _))⟩ : W)
    ⟪repaired U ((physical a (v j)).metric ε) ρ (r₁ z),r₁ z'⟫_ℝ =
      ⟪repaired W ((physical a (v i)).metric ε) ρ (r₂ z),r₂ z'⟫_ℝ := by
  have ha (k : Fin w.n) := (hx k k.isLt).1
  have hc (k : Fin w.n) := w.fixed k k.isLt (x k) (ha k)
  exact neighboring_match a (v j) (v i) hi (ha j) (ha i) (hc j) (hc i) hv
    (congrArg w.a hji) ρ hu hw z z'

end DrumProof.Grid.Mask.Partition
