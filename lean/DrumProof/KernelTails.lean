-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.DyadicPanel
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real

theorem small_kernel (y : ℝ) {s : ℝ} (hs : 0 < s) :
    |ratKernel y s| ≤ 2 * s ^ (-(1/2):ℝ) := by
  have h : |(y^2+s*y)/(y^2+s^2)| ≤ 2 := by
    rw [abs_div,abs_of_pos (show 0 < y^2+s^2 by positivity),div_le_iff₀ (by positivity)]
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (s+y)],by nlinarith [sq_nonneg (s-y)]⟩
  rw [ratKernel,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (√s)⁻¹),
    Real.rpow_neg hs.le,← sqrt_eq_rpow,mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem large_kernel {y : ℝ} (hy : |y| ≤ 1) {s : ℝ} (hs : 1 ≤ s) :
    |ratKernel y s| ≤ 2 * s ^ (-(3/2):ℝ) := by
  have hsp : 0 < s := zero_lt_one.trans_le hs
  have h : |(y^2+s*y)/(y^2+s^2)| ≤ 2 / s := by
    rw [abs_div,abs_of_pos (show 0 < y^2+s^2 by positivity)]
    apply (div_le_div_iff₀ (by positivity) hsp).mpr
    have hh : |y^2+s*y| ≤ 2*s := by
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_of_pos hsp,abs_of_nonneg (sq_nonneg _),← sq_abs]
      nlinarith [abs_nonneg y]
    nlinarith [mul_le_mul_of_nonneg_right hh hsp.le]
  have he : s ^ (-(3/2):ℝ) = (√s)⁻¹ / s := by
    rw [Real.rpow_neg hsp.le,show (3/2:ℝ) = 1/2+1 by norm_num,
      Real.rpow_add hsp,Real.rpow_one,← sqrt_eq_rpow,mul_inv,div_eq_mul_inv]
  rw [ratKernel,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (√s)⁻¹),he]
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (√s)⁻¹)).trans_eq (by ring)

private theorem dominate {y : ℝ} {S : Set ℝ} (hs : MeasurableSet S) {g : ℝ → ℝ}
    (hg : IntegrableOn g S) (h : ∀ s ∈ S, |ratKernel y s| ≤ g s) :
    IntegrableOn (ratKernel y) S ∧ |∫ s in S, ratKernel y s| ≤ ∫ s in S, g s := by
  have hm : Measurable (ratKernel y) := by unfold ratKernel; fun_prop
  have hi : IntegrableOn (ratKernel y) S := by
    refine hg.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) hs] with t ht
    exact (Real.norm_eq_abs _).le.trans (h _ ht)
  exact ⟨hi,abs_integral_le_integral_abs.trans (setIntegral_mono_on hi.abs hg hs h)⟩

theorem small_tail (y : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    IntegrableOn (ratKernel y) (Ioc 0 b) ∧ |∫ s in Ioc 0 b, ratKernel y s| ≤ 4*√b := by
  have hi : IntegrableOn (fun s : ℝ => s ^ (-(1/2):ℝ)) (Ioc 0 b) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mp
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
  obtain ⟨hg,h⟩ := dominate measurableSet_Ioc (hi.const_mul 2)
    (fun s hs => small_kernel y hs.1)
  refine ⟨hg,h.trans_eq ?_⟩
  rw [integral_const_mul,← intervalIntegral.integral_of_le hb,
    integral_rpow (Or.inl (by norm_num)),show -(1/2:ℝ)+1 = 1/2 by norm_num,
    Real.zero_rpow (by norm_num),← sqrt_eq_rpow]
  ring

theorem large_tail {y : ℝ} (hy : |y| ≤ 1) {b : ℝ} (hb : 1 ≤ b) :
    IntegrableOn (ratKernel y) (Ioi b) ∧ |∫ s in Ioi b, ratKernel y s| ≤ 4*(√b)⁻¹ := by
  have hp : 0 < b := zero_lt_one.trans_le hb
  have hh : -(3/2:ℝ) < -1 := by norm_num
  obtain ⟨hg,h⟩ := dominate measurableSet_Ioi ((integrableOn_Ioi_rpow_of_lt hh hp).const_mul 2)
    (fun s hs => large_kernel hy (hb.trans (mem_Ioi.mp hs).le))
  refine ⟨hg,h.trans_eq ?_⟩
  rw [integral_const_mul,integral_Ioi_rpow_of_lt hh hp,show -(3/2:ℝ)+1 = -(1/2) by norm_num,
    Real.rpow_neg hp.le,← sqrt_eq_rpow]
  ring

/-- Truncate on both sides. This keeps every panel rational in the same
variable, with no polynomial remainder at the large endpoint. -/
theorem tail_cut {y : ℝ} (hy : |y| ≤ 1) {b : ℝ} (hb : 1 ≤ b) :
    |π*√2*√(max y 0) - ∫ s in Ioc b⁻¹ b, ratKernel y s| ≤ 8*(√b)⁻¹ := by
  have hp := zero_lt_one.trans_le hb
  have hq : 0 ≤ b⁻¹ := by positivity
  have hn := (inv_le_one_of_one_le₀ hb).trans hb
  obtain ⟨hs,hl⟩ := small_tail y hq
  obtain ⟨ht,hr⟩ := large_tail hy hb
  have hm := (small_tail y hp.le).1.mono_set (Ioc_subset_Ioc_left hq)
  have he := setIntegral_union (μ := volume) (f := ratKernel y)
    (show Disjoint (Ioc 0 b⁻¹) (Ioc b⁻¹ b) from disjoint_left.mpr
      (fun _ h₁ h₂ => h₂.1.not_ge h₁.2)) measurableSet_Ioc hs hm
  have hf := setIntegral_union (μ := volume) (f := ratKernel y)
    (show Disjoint (Ioc 0 b) (Ioi b) from disjoint_left.mpr
      (fun _ h₁ h₂ => (mem_Ioi.mp h₂).not_ge h₁.2)) measurableSet_Ioi (small_tail y hp.le).1 ht
  rw [Ioc_union_Ioc_eq_Ioc hq hn] at he
  rw [Ioc_union_Ioi_eq_Ioi hp.le,rational_identity,he] at hf
  rw [hf,show ∀ a b c : ℝ, a+b+c-b = a+c by intros; ring]
  rw [sqrt_inv] at hl
  exact (abs_add_le _ _).trans (by linarith only [hl,hr])

end DrumProof.Grid.Frequency
