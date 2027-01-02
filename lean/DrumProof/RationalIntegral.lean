-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open MeasureTheory Real Set Filter
open scoped Topology

def ratKernel (y s : ℝ) := (√s)⁻¹*((y^2+s*y)/(y^2+s^2))

private def primitive (t : ℝ) := √2*(arctan (√2*t+1)+arctan (√2*t-1))
private def scaled (t : ℝ) := 2*((1+t^2)/(1+t^4))

private theorem primitive_derivative (t : ℝ) : HasDerivAt primitive (scaled t) t := by
  have h : HasDerivAt (fun x => √2*x) (√2) t := by
    simpa using (hasDerivAt_id' t).const_mul (√2)
  have hh := (((h.add_const 1).arctan).add ((h.sub_const 1).arctan)).const_mul (√2)
  convert hh using 1
  · rfl
  unfold scaled
  have he : √2^2 = (2:ℝ) := sq_sqrt (by norm_num)
  field_simp
  ring_nf
  have he' : √2^4 = (4:ℝ) := by rw [show (4:ℕ) = 2*2 by decide,pow_mul,he]; norm_num
  simp only [he,he']
  ring

theorem positive_kernel : (∫ s in Ioi (0:ℝ), ratKernel 1 s) = π * √2 := by
  have h : Tendsto (fun t : ℝ => √2*t) atTop atTop :=
    tendsto_id.const_mul_atTop (by positivity)
  have ha (b : ℝ) : Tendsto (fun t : ℝ => √2*t+b) atTop atTop := by
    apply tendsto_atTop.2
    intro z
    filter_upwards [h.eventually (eventually_ge_atTop (z-b))] with t ht
    exact sub_le_iff_le_add.mp ht
  have hlim := tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop
  have h₁ : Tendsto primitive atTop (𝓝 (√2*(π/2+π/2))) :=
    by
      unfold primitive
      simpa [Function.comp_def,sub_eq_add_neg] using
        ((hlim.comp (ha 1)).add (hlim.comp (ha (-1)))).const_mul (√2)
  have hi := integral_Ioi_of_hasDerivAt_of_nonneg' (a := 0)
    (fun t _ => primitive_derivative t) (fun _ _ => by unfold scaled; positivity) h₁
  rw [← integral_comp_rpow_Ioi_of_pos (by norm_num : (0:ℝ) < 2)]
  apply Eq.trans _ (hi.trans (by unfold primitive; rw [mul_zero,zero_add,zero_sub,arctan_neg]; ring))
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  dsimp only [ratKernel,scaled]
  rw [Real.rpow_two,Real.sqrt_sq (mem_Ioi.mp hx).le,
    show (2:ℝ)-1 = 1 by norm_num,Real.rpow_one,smul_eq_mul]
  have hx' : 0 < x := hx
  field_simp

theorem negative_kernel : (∫ s in Ioi (0:ℝ), ratKernel (-1) s) = 0 := by
  have h := integral_comp_rpow_Ioi (ratKernel (-1)) (by norm_num : (-1:ℝ) ≠ 0)
  have he : (∫ x in Ioi (0:ℝ), (|(-1:ℝ)| * x ^ ((-1:ℝ)-1)) • ratKernel (-1) (x ^ (-1:ℝ))) =
      ∫ x in Ioi (0:ℝ), -(ratKernel (-1) x) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have hp : 0 < x := hx
    dsimp only [ratKernel]
    rw [show (-1:ℝ)-1 = -2 by norm_num,Real.rpow_neg hp.le,Real.rpow_two,
      Real.rpow_neg_one,Real.sqrt_inv,smul_eq_mul,abs_neg,abs_one]
    have hs := sqrt_pos.mpr hp
    field_simp
    ring_nf
    rw [sq_sqrt hp.le]
    ring
  rw [integral_neg] at he
  simp only [smul_eq_mul] at h he
  linarith

theorem rescale_kernel {y : ℝ} (hy : y ≠ 0) (s : ℝ) :
    |y| * ratKernel y (|y| * s) = √|y| * ratKernel (y/|y|) s := by
  have hp := abs_pos.mpr hy
  unfold ratKernel
  rw [sqrt_mul hp.le]
  have h₁ : y^2 + (|y| * s)^2 ≠ 0 := by positivity
  have h₂ : (y/|y|)^2+s^2 ≠ 0 := by positivity
  by_cases hs : √s = 0
  · simp [hs]
  have h₀ := sqrt_pos.mpr hp
  field_simp
  ring_nf
  rw [sq_sqrt hp.le]
  ring

theorem rational_identity (y : ℝ) :
    (∫ s in Ioi (0:ℝ), ratKernel y s) = π*√2 * √(max y 0) := by
  by_cases hy : y = 0
  · simp [hy,ratKernel]
  have he := integral_comp_mul_left_Ioi' (ratKernel y) 0 (abs_pos.mpr hy)
  rw [mul_zero,smul_eq_mul,← integral_const_mul] at he
  simp_rw [rescale_kernel hy] at he
  rw [← he,integral_const_mul]
  rcases lt_or_gt_of_ne hy with h|h
  · rw [max_eq_right h.le,sqrt_zero,abs_of_neg h,div_neg,div_self hy,negative_kernel]
    ring
  rw [max_eq_left h.le,abs_of_pos h,div_self hy,positive_kernel,mul_comm]

end DrumProof.Grid.Frequency
