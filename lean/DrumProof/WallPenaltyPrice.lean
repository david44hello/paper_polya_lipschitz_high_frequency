-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.WallForm
public import DrumProof.SectionErrors
public import DrumProof.FormDifference
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter Metric Phase
open scoped ENNReal InnerProductSpace FourierTransform Topology symmDiff

set_option autoImplicit false

variable {m : ℕ} {S : Set (E m)} {u v : E m → ℝ} {b A δ P : ℝ}

/-- Squared norm of the inverse Fourier kernel restricted to the middle band. -/
def wallPenaltyPrice (m : ℕ) := ((2*π)^m)⁻¹ * vol (middle m)

theorem wall_penalty_price_nonneg (m : ℕ) : 0 ≤ wallPenaltyPrice m :=
  mul_nonneg (by positivity) (vol_nonneg _)

private theorem middle_pointwise (hu : u ∈ testFunctions S) (y : E m) :
    portion (middle m) u y ^ 2 ≤ wallPenaltyPrice m * mass u := by
  have hs : middle m ⊆ ball 0 2 :=
    fun ξ hξ => mem_ball_zero_iff.mpr (by nlinarith [hξ.2])
  have hf : volume (middle m) ≠ ⊤ := measure_ne_top_of_subset hs measure_ball_lt_top.ne
  let z := (-(2*π)⁻¹) • y
  have he : 𝓕 ((middle m).indicator (amplitude u)) z =
      ∫ ξ, plane (middle m) z ξ * amplitude u ξ := by
    rw [Real.fourier_eq']
    apply integral_congr_ae
    filter_upwards with ξ
    by_cases h : ξ ∈ middle m <;> simp [plane,h,smul_eq_mul]
  have hr : portion (middle m) u y = normal m * row volume (plane (middle m) z) (amplitude u) := by
    rw [portion,inverse_formula,he,row,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero]
  obtain ⟨ha,hm⟩ := amplitude_mass hu
  have h := row_bound (plane_mem (middle_meas m) hf z) ha
  simp_rw [plane_norm] at h
  rw [integral_indicator (middle_meas m),setIntegral_const,smul_eq_mul,mul_one,hm] at h
  rw [hr,mul_pow,wallPenaltyPrice,← normal_sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

/-- A finite wall measure enters the bound only through its total mass. -/
theorem wall_penalty_le (ν : Measure (E m)) [IsFiniteMeasure ν] (hb : 0 ≤ b)
    (hu : u ∈ testFunctions S) :
    wallPenalty b ν u ≤ b * wallPenaltyPrice m * ν.real univ * mass u := by
  have h := integral_mono (portion_square hu (middle_meas m) ν)
    (integrable_const _) (middle_pointwise hu)
  rw [integral_const,smul_eq_mul] at h
  exact (mul_le_mul_of_nonneg_left h hb).trans_eq (by ring)

theorem exists_wall_penalty_price (m : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (ν : Measure (E m)) [IsFiniteMeasure ν] {b : ℝ}, 0 ≤ b →
      ∀ {S : Set (E m)} {u : E m → ℝ}, u ∈ testFunctions S →
        wallPenalty b ν u ≤ b * A * ν.real univ * mass u := by
  refine ⟨wallPenaltyPrice m,wall_penalty_price_nonneg m,?_⟩
  intro ν _ b hb S u hu
  exact wall_penalty_le ν hb hu

/-- Quadraticity on the smooth tests holds even for a singular finite wall measure. -/
theorem wall_penalty_quad (S : Set (E m)) (b : ℝ) (ν : Measure (E m)) [IsFiniteMeasure ν] :
    QuadraticOn (fun w : testFunctions S => wallPenalty b ν w.val) := by
  let T := testFunctions S
  obtain ⟨g,hg⟩ := trial_linear T.subtype (fun w => w.property)
  change ∀ w : T, g w = amplitude w.val at hg
  have hi (w : T) : Integrable ((middle m).indicator (amplitude w.val)) :=
    (amplitude_integrable w.property).indicator (middle_meas m)
  let L : T →ₗ[ℝ] E m → ℝ :=
    { toFun := fun w => portion (middle m) w.val
      map_add' := by
        intro w z
        unfold portion
        rw [← hg (w+z),map_add,hg w,hg z,Set.indicator_add',inverse_add (hi w) (hi z)]
      map_smul' := by
        intro c w
        have he : (middle m).indicator (c • g w) = c • (middle m).indicator (g w) := by
          funext ξ
          by_cases h : ξ ∈ middle m <;> simp [h]
        unfold portion
        rw [← hg (c • w),map_smul,he,hg w,inverse_smul]
        rfl }
  have hm (w : T) : MemLp (L w) 2 ν :=
    (memLp_two_iff_integrable_sq
      (portion_continuous w.property (middle_meas m)).aestronglyMeasurable).mpr
      (portion_square w.property (middle_meas m) ν)
  exact (integral_quad L hm).mul b

/-- Any uniform mass bound on the wall penalty gives the same price in the difference. -/
theorem wall_penalty_difference_of_le (ν : Measure (E m)) [IsFiniteMeasure ν]
    (hb : 0 ≤ b) (hA : 0 ≤ A)
    (hprice : ∀ {w : E m → ℝ}, w ∈ testFunctions S →
      wallPenalty b ν w ≤ b * A * ν.real univ * mass w)
    (hu : u ∈ testFunctions S) (hv : v ∈ testFunctions S)
    (hd : 0 < δ) (hs : δ ≤ 1) (hx : mass u ≤ P) (hy : mass (v-u) ≤ δ^2 * P) :
    |wallPenalty b ν v - wallPenalty b ν u| ≤ 3 * δ * (b * A * ν.real univ * P) := by
  have hC : 0 ≤ b * A * ν.real univ := mul_nonneg (mul_nonneg hb hA) measureReal_nonneg
  have hP : 0 ≤ P := le_trans (show 0 ≤ mass u from integral_nonneg fun _ => sq_nonneg _) hx
  refine quadratic_difference (wall_penalty_quad S b ν) (fun w => wall_penalty_nonneg hb ν w.val)
    hd hs (mul_nonneg hC hP) (x := ⟨u,hu⟩) (y := ⟨v,hv⟩) ?_ ?_
  · exact (hprice hu).trans (mul_le_mul_of_nonneg_left hx hC)
  exact (hprice ((testFunctions S).sub_mem hv hu)).trans
    ((mul_le_mul_of_nonneg_left hy hC).trans_eq (mul_left_comm _ _ _))

theorem wall_penalty_difference (ν : Measure (E m)) [IsFiniteMeasure ν] (hb : 0 ≤ b)
    (hu : u ∈ testFunctions S) (hv : v ∈ testFunctions S)
    (hd : 0 < δ) (hs : δ ≤ 1) (hx : mass u ≤ P) (hy : mass (v-u) ≤ δ^2 * P) :
    |wallPenalty b ν v - wallPenalty b ν u| ≤
      3 * δ * (b * wallPenaltyPrice m * ν.real univ * P) :=
  wall_penalty_difference_of_le ν hb (wall_penalty_price_nonneg m)
    (fun hw => wall_penalty_le ν hb hw) hu hv hd hs hx hy

end DrumProof.Grid.Frequency
