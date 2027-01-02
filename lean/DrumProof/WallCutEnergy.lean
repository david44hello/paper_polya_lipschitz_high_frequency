-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.SmoothWallCut
public import DrumProof.WallForm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open MeasureTheory Set Real Filter InnerProductSpace Barrier
open scoped ContDiff

set_option autoImplicit false

variable {m : ℕ} {K D S : Set (E m)} {θ u : E m → ℝ} {C : ℝ}

private theorem wall_gap_eq (v : E m → ℝ) :
    gapIntegral volume v (gradient v) = mass v - energy v := by
  have h : (fun x => ‖gradient v x‖ ^ 2) = gradSq v := by
    funext x
    rw [EuclideanSpace.real_norm_sq_eq, gradSq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pd, ← inner_gradient_left, EuclideanSpace.inner_single_right]
    simp
  rw [gapIntegral, h]
  rfl

private theorem wall_gradient_continuous {v : E m → ℝ} (hv : ContDiff ℝ ∞ v) :
    Continuous (gradient v) :=
  (toDual ℝ (E m)).symm.continuous.comp (hv.continuous_fderiv (by simp))

private theorem wall_clipped_gradient (hθ : ContDiff ℝ ∞ θ) (hu : ContDiff ℝ ∞ u) :
    gradient (clipped θ u) = clippedGrad θ u (gradient u) (gradient θ) := by
  funext x
  have ht := (hθ.differentiable (by simp) x).hasFDerivAt
  have hd := (hu.differentiable (by simp) x).hasFDerivAt
  apply (toDual ℝ (E m)).injective
  rw [toDual_gradient, clippedGrad, map_sub, map_smul, map_smul, map_smul,
    toDual_gradient, toDual_gradient]
  unfold clipped
  rw [(ht.cos.fun_mul hd).fderiv, smul_comm (u x), neg_smul, sub_eq_add_neg]

/-- The smooth wall cut controls both losses with the same exterior budget.
The support hypothesis is used separately by `clipped_test` for membership
in the target test space. -/
theorem smooth_wall_comparison (hK : MeasurableSet K) (hθ : ContDiff ℝ ∞ θ)
    (ht : ∀ x, 0 ≤ θ x ∧ θ x ≤ π / 2 ∧ ‖gradient θ x‖ ≤ C)
    (hz : ∀ x ∈ K, θ x = 0) (_hs : tsupport (fun x => cos (θ x)) ⊆ D)
    (hu : u ∈ testFunctions S)
    {ζ γ G T L wall loss : ℝ} (hζ : 0 ≤ ζ) (hG : 0 ≤ G) (hw : 0 ≤ wall)
    (hb : (∫ x in Kᶜ, u x ^ 2) + wall ≤ (ζ*G)^2)
    (hl : L ≤ mass u - energy u + γ*G^2)
    (hm : mass (clipped θ u) - energy (clipped θ u) - wall ≤ T)
    (he : loss^2 = ∫ x, (clipped θ u x - u x)^2) :
    loss ≤ ζ*G ∧ L ≤ T + (γ + (1+C^2)*ζ^2)*G^2 := by
  have hp : MemLp (gradient u) 2 volume :=
    (wall_gradient_continuous hu.1).memLp_of_hasCompactSupport
      ((hu.2.1.fderiv ℝ).comp_left (g := (toDual ℝ (E m)).symm) (map_zero _))
  refine cutoff_comparison θ u (gradient u) (gradient θ) hK.compl
    hθ.continuous.aestronglyMeasurable (wall_gradient_continuous hθ).aestronglyMeasurable
    (Eventually.of_forall fun x _ => ht x)
    (Eventually.of_forall fun x hx => hz x (not_not.mp hx))
    (hu.1.continuous.memLp_of_hasCompactSupport hu.2.1) hp hζ hG hw hb ?_ ?_ he
  · rwa [wall_gap_eq]
  · rwa [← wall_clipped_gradient hθ hu.1, wall_gap_eq]

end DrumProof.Grid.Frequency
