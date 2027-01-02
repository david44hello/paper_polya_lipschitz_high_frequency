-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.BallConditions
public import DrumProof.AffinePath
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real

set_option autoImplicit false

variable {d : ℕ} {F : Set (E d)} {e : E d} {u : E d → ℝ} {C l s t δ : ℝ}

private theorem point_ball_coordinates {R : ℝ} (f : Frame e) (he : ‖e‖ = 1)
    {y : E (d-1)} (hx : f.point (t,y) ∈ Metric.ball 0 R) :
    |t| < R ∧ y ∈ Metric.ball 0 R := by
  rw [Metric.mem_ball, dist_zero_right] at hx
  have hR : 0 ≤ R := (norm_nonneg _).trans hx.le
  have h : t^2 + ‖y‖^2 < R^2 :=
    (orient_norm f he (y,t)).symm.trans_lt ((sq_lt_sq₀ (norm_nonneg _) hR).mpr hx)
  rw [Metric.mem_ball, dist_zero_right, ← sq_lt_sq₀ (abs_nonneg _) hR, sq_abs,
    ← sq_lt_sq₀ (norm_nonneg _) hR]
  exact ⟨(le_add_of_nonneg_right (sq_nonneg _)).trans_lt h,
    (le_add_of_nonneg_left (sq_nonneg _)).trans_lt h⟩

theorem slice_support {R : ℝ} (f : Frame e) (he : ‖e‖ = 1) (hf : F ⊆ Metric.ball 0 R)
    (hu : u ∈ testFunctions F) (t : ℝ) :
    sectionFn f u t ∈ testFunctions (Metric.ball 0 R) := by
  have hs := section_test_fn f hu t
  refine ⟨hs.1, hs.2.1, fun y hy => ?_⟩
  exact (point_ball_coordinates f he (hf (hs.2.2 hy))).2

theorem height_zero {R : ℝ} (f : Frame e) (he : ‖e‖ = 1) (hf : F ⊆ Metric.ball 0 R)
    (hu : u ∈ testFunctions F) {t : ℝ} (ht : R ≤ |t|) : sectionFn f u t = 0 := by
  funext y
  change u (f.point (t,y)) = 0
  by_contra hn
  have hx := hu.2.2 (subset_tsupport u (Function.mem_support.mpr hn))
  exact ht.not_gt (point_ball_coordinates f he (hf hx)).1

variable {m : ℕ} {v : E m → ℝ} {R : ℝ}

theorem local_mass_bound (hv : v ∈ testFunctions (Metric.ball 0 R))
    (hb : ∀ y, |v y| ≤ C) : mass v ≤ C^2 * vol (Metric.ball (0 : E m) R) := by
  calc
    mass v = ∫ y in Metric.ball (0 : E m) R, v y ^ 2 := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      have hz : v y = 0 := by
        by_contra hn
        exact hy (hv.2.2 (subset_tsupport v (Function.mem_support.mpr hn)))
      simp [hz]
    _ ≤ ∫ _ in Metric.ball (0 : E m) R, C^2 := by
      refine integral_mono (test_sq_integrable hv).integrableOn
        (integrableOn_const measure_ball_lt_top.ne) (fun y => ?_)
      exact sq_le_sq.mpr ((hb y).trans (le_abs_self C))
    _ = _ := by rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl

theorem local_energy_bound (hv : v ∈ testFunctions (Metric.ball 0 R))
    (hb : ∀ i y, |pd i v y| ≤ C) :
    energy v ≤ m * (C^2 * vol (Metric.ball (0 : E m) R)) := by
  calc
    energy v = ∑ i, mass (pd i v) := by
      unfold energy gradSq mass
      rw [integral_finsetSum _ fun i _ => test_sq_integrable (partial_test hv i)]
    _ ≤ ∑ _i : Fin m, C^2 * vol (Metric.ball (0 : E m) R) :=
      Finset.sum_le_sum fun i _ => local_mass_bound (partial_test hv i) (hb i)
    _ = _ := by simp

end DrumProof.Grid.Frequency
