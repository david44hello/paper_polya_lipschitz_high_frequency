-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

@[expose] public noncomputable section

namespace DrumProof.PanelKernel

def root (z : ℂ) : ℂ := z ^ (1/2:ℂ)

theorem root_sq (z : ℂ) : root z ^ 2 = z := by
  rw [root,← Complex.cpow_mul_nat]
  norm_num

def kernel (y : ℝ) (z : ℂ) : ℂ :=
  (root z)⁻¹ * ((y : ℂ) ^ 2 + z * (y : ℂ)) /
    ((y : ℂ) ^ 2 + z ^ 2)

private theorem disk_estimates {z : ℂ}
    (hz : z ∈ Metric.closedBall (3 / 2 : ℂ) (3 / 4)) :
    3 / 4 ≤ z.re ∧ ‖z‖ ≤ 9 / 4 := by
  rw [Metric.mem_closedBall, dist_eq_norm,
    show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by norm_num] at hz
  constructor
  · have h := Complex.re_le_norm (((3 / 2 : ℝ) : ℂ) - z)
    rw [Complex.sub_re, Complex.ofReal_re, norm_sub_rev] at h
    linarith only [h, hz]
  · have h := norm_add_le (z - ((3 / 2 : ℝ) : ℂ)) ((3 / 2 : ℝ) : ℂ)
    rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)] at h
    linarith only [h, hz]

private theorem denominator_factorization (y : ℝ) (z : ℂ) :
    (y : ℂ) ^ 2 + z ^ 2 =
      (z + Complex.I * (y : ℂ)) * (z - Complex.I * (y : ℂ)) := by
  calc
    _ = z ^ 2 - Complex.I ^ 2 * (y : ℂ) ^ 2 := by
      rw [Complex.I_sq]
      ring
    _ = _ := by ring

private theorem factor_norms (y : ℝ) (z : ℂ) :
    z.re ≤ ‖z + Complex.I * (y : ℂ)‖ ∧
    z.re ≤ ‖z - Complex.I * (y : ℂ)‖ := by
  have hiy : (Complex.I * (y : ℂ)).re = 0 := by
    rw [Complex.mul_re]
    simp
  constructor
  · simpa only [Complex.add_re, hiy, add_zero] using
      Complex.re_le_norm (z + Complex.I * (y : ℂ))
  · simpa only [Complex.sub_re, hiy, sub_zero] using
      Complex.re_le_norm (z - Complex.I * (y : ℂ))

private theorem denominator_ne_zero (y : ℝ) {z : ℂ} (hz : 0 < z.re) :
    (y : ℂ) ^ 2 + z ^ 2 ≠ 0 := by
  obtain ⟨hp, hm⟩ := factor_norms y z
  rw [denominator_factorization]
  exact mul_ne_zero (norm_pos_iff.mp (hz.trans_le hp))
    (norm_pos_iff.mp (hz.trans_le hm))

private theorem norm_inv_sqrt_le {z : ℂ} (hz : 3 / 4 ≤ z.re) :
    ‖(root z)⁻¹‖ ≤ 2 := by
  have hn : 3 / 4 ≤ ‖z‖ := hz.trans (Complex.re_le_norm z)
  have hs : (1 / 2 : ℝ) ≤ ‖root z‖ := by
    by_contra! h
    have ht := mul_self_le_mul_self (norm_nonneg (root z)) h.le
    rw [← pow_two, ← norm_pow, root_sq] at ht
    linarith only [ht, hn]
  rw [norm_inv, ← one_div, div_le_iff₀
    (by linarith only [hs] : 0 < ‖root z‖)]
  linarith only [hs]

theorem norm_kernel_le (y : ℝ) {z : ℂ}
    (hz : z ∈ Metric.closedBall (3 / 2 : ℂ) (3 / 4)) :
    ‖kernel y z‖ ≤ 56 := by
  obtain ⟨hre, hnorm⟩ := disk_estimates hz
  obtain ⟨hp, hm⟩ := factor_norms y z
  have ha : 3 / 4 ≤ ‖z + Complex.I * (y : ℂ)‖ := hre.trans hp
  have hb : 3 / 4 ≤ ‖z - Complex.I * (y : ℂ)‖ := hre.trans hm
  have hden : 0 < ‖z + Complex.I * (y : ℂ)‖ *
      ‖z - Complex.I * (y : ℂ)‖ :=
    mul_pos (by linarith only [ha]) (by linarith only [hb])
  have hsum : ‖(y : ℂ) + z‖ ≤ 7 * ‖z + Complex.I * (y : ℂ)‖ := by
    have hy := norm_sub_le (z + Complex.I * (y : ℂ)) z
    rw [show z + Complex.I * (y : ℂ) - z = Complex.I * (y : ℂ) by ring,
      norm_mul, Complex.norm_I, one_mul] at hy
    exact (norm_add_le _ _).trans (by linarith only [hy, ha, hnorm])
  have hy : ‖(y : ℂ)‖ ≤ 4 * ‖z - Complex.I * (y : ℂ)‖ := by
    have h := norm_sub_le z (z - Complex.I * (y : ℂ))
    rw [sub_sub_cancel, norm_mul, Complex.norm_I, one_mul] at h
    linarith only [h, hb, hnorm]
  have hi := norm_inv_sqrt_le hre
  unfold kernel
  rw [show (y : ℂ) ^ 2 + z * (y : ℂ) =
      ((y : ℂ) + z) * (y : ℂ) by ring,
    denominator_factorization]
  simp only [norm_div, norm_mul]
  rw [div_le_iff₀ hden]
  calc
    _ ≤ 2 * ((7 * ‖z + Complex.I * (y : ℂ)‖) *
        (4 * ‖z - Complex.I * (y : ℂ)‖)) :=
      mul_le_mul hi
        (mul_le_mul hsum hy (norm_nonneg _) (by positivity))
        (by positivity) (by norm_num)
    _ = _ := by ring

theorem kernel_analyticOnNhd_rightHalfPlane (y : ℝ) :
    AnalyticOnNhd ℂ (kernel y) {z : ℂ | 0 < z.re} := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  refine DifferentiableOn.analyticOnNhd ?_ hopen
  intro z hz
  change 0 < z.re at hz
  have hslit : z ∈ Complex.slitPlane := Or.inl hz
  have hroot : DifferentiableAt ℂ root z := by
    have hid : DifferentiableAt ℂ (fun w : ℂ => w) z :=
      differentiableAt_id
    unfold root
    exact hid.cpow (differentiableAt_const _) hslit
  have hroot_ne : root z ≠ 0 := by
    intro h
    have he : z = 0 := by
      simpa [h] using (root_sq z).symm
    simp [he] at hz
  have hnum : DifferentiableAt ℂ
      (fun w : ℂ => (y : ℂ) ^ 2 + w * (y : ℂ)) z := by
    fun_prop
  have hden : DifferentiableAt ℂ
      (fun w : ℂ => (y : ℂ) ^ 2 + w ^ 2) z := by
    fun_prop
  exact (((hroot.inv hroot_ne).mul hnum).div hden
    (denominator_ne_zero y hz)).differentiableWithinAt

theorem kernel_analyticOnNhd (y : ℝ) :
    AnalyticOnNhd ℂ (kernel y)
      (Metric.closedBall (3 / 2 : ℂ) (3 / 4)) := by
  intro z hz
  have hre := (disk_estimates hz).1
  exact kernel_analyticOnNhd_rightHalfPlane y z
    (show 0 < z.re by linarith only [hre])

end DrumProof.PanelKernel
