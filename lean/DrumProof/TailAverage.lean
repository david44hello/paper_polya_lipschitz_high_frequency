-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.WeightedTail
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open MeasureTheory Set Filter Real Metric

variable {T a : ℝ} {m : ℕ}

def swing (a t : ℝ) := 2 - 2*cos (2*π*a*t)

theorem swing_bounds (a t : ℝ) : 0 ≤ swing a t ∧ swing a t ≤ 4 := by
  unfold swing
  constructor <;> linarith only [neg_one_le_cos (2*π*a*t),cos_le_one (2*π*a*t)]

theorem swing_integrable (a T : ℝ) : IntegrableOn (swing a) (Ioc 0 T) :=
  (show Continuous (swing a) by unfold swing; fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self

theorem integral_swing (ht : 0 < T) (ha : 1 ≤ T*|a|) :
    T ≤ ∫ t in Ioc 0 T, swing a t := by
  let b := 2*π*a
  have h₁ : 2 ≤ T*|b| := by
    unfold b
    rw [abs_mul,abs_of_pos (by positivity : 0 < 2*π)]
    linarith only [mul_le_mul_of_nonneg_left ha pi_pos.le,pi_gt_three]
  have hb : b ≠ 0 := by intro h; rw [h,abs_zero,mul_zero] at h₁; norm_num at h₁
  have h₂ : b⁻¹ * sin (b*T) ≤ T/2 := by
    apply (le_abs_self _).trans
    rw [abs_mul,abs_inv]
    exact (mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)).trans
      ((inv_le_iff_one_le_mul₀ (abs_pos.mpr hb)).mpr (by linarith only [h₁]))
  have hi : IntegrableOn (fun t => 2*cos (b*t)) (Ioc 0 T) :=
    (show Continuous (fun t => 2*cos (b*t)) by fun_prop).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  change T ≤ ∫ t in Ioc 0 T, 2-2*cos (b*t)
  rw [integral_sub (integrableOn_const (by simp : volume (Ioc 0 T) ≠ ⊤)) hi,
    setIntegral_const,volume_real_Ioc_of_le ht.le,smul_eq_mul,integral_const_mul,
    ← intervalIntegral.integral_of_le ht.le,intervalIntegral.integral_comp_mul_left cos hb,
    integral_cos,mul_zero,sin_zero,smul_eq_mul]
  linarith only [h₂]

def sweep (t : ℝ) (y : E m) := ∑ j, swing (y j) t

theorem sweep_nonneg (t : ℝ) (y : E m) : 0 ≤ sweep t y :=
  Finset.sum_nonneg fun _ _ => (swing_bounds _ _).1

theorem sweep_upper (t : ℝ) (y : E m) : sweep t y ≤ m * (4:ℝ) := by
  simpa [sweep] using (Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => (swing_bounds (y i) t).2))

theorem sweep_lower (hm : 1 ≤ m) (ht : 0 < T) {y : E m} (hy : m ≤ T * ‖y‖) :
    T ≤ ∫ t in Ioc 0 T, sweep t y := by
  have hex : ∃ i, 1 ≤ T * |y i| := by
    by_contra! hn
    have : NeZero m := ⟨by omega⟩
    have hl : (T*‖y‖)^2 < (m:ℝ) := by
      rw [mul_pow,EuclideanSpace.real_norm_sq_eq,Finset.mul_sum]
      suffices (∑ i, T^2*(y i)^2) < ∑ _ : Fin m, (1:ℝ) by simpa using this
      apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      intro i _
      have h := pow_lt_pow_left₀ (hn i) (mul_nonneg ht.le (abs_nonneg _))
        (by decide : (2:ℕ) ≠ 0)
      simpa only [mul_pow,sq_abs,one_pow] using h
    nlinarith [show (1:ℝ) ≤ m by exact_mod_cast hm]
  obtain ⟨i,hi⟩ := hex
  refine (integral_swing ht hi).trans ?_
  apply integral_mono (swing_integrable _ _) (integrable_finsetSum _
    (fun j _ => swing_integrable (y j) T))
  intro t
  exact Finset.single_le_sum (f := fun j => swing (y j) t)
    (fun _ _ => (swing_bounds _ _).1) (Finset.mem_univ i)

end DrumProof.Grid.Frequency
