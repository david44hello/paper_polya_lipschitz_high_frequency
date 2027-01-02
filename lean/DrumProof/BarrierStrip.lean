-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Barrier
open Set MeasureTheory Filter Real
open scoped ENNReal

theorem cross_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, |f x| * |g x| ∂μ) ≤ √(∫ x, f x ^ 2 ∂μ) * √(∫ x, g x ^ 2 ∂μ) := by
  have hp : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
  have h := integral_mul_norm_le_Lp_mul_Lq (μ := μ) (f := f) (g := g) hp
    (by norm_num; exact hf) (by norm_num; exact hg)
  simpa only [Real.norm_eq_abs,Real.rpow_two,sq_abs,Real.sqrt_eq_rpow] using h

variable {u : ℝ → ℝ} {a b t ℓ : ℝ}

private theorem part_ac (hu : AbsolutelyContinuousOnInterval u a b) (ht : t ∈ Ioc a b) :
    AbsolutelyContinuousOnInterval u a t :=
  hu.mono (by rw [uIcc_of_le ht.1.le,uIcc_of_le (ht.1.le.trans ht.2)]
              exact Icc_subset_Icc_right ht.2)

/-- A bound for the endpoint using the mixed term on the very same unit interval. -/
theorem trace_one (hu : AbsolutelyContinuousOnInterval u a (a+1))
    (hf : MemLp u 2) (hg : MemLp (deriv u) 2) :
    u a ^ 2 ≤ ∫ x in Ioc a (a+1), u x ^ 2 + 2 * (|u x| * |deriv u x|) := by
  let J := Ioc a (a+1)
  let g := fun x => |u x| * |deriv u x|
  have hi : Integrable g := hf.norm.integrable_mul hg.norm
  have h (x : ℝ) (hx : x ∈ J) :
      u a ^ 2 - 2 * (∫ y in J, g y) ≤ u x ^ 2 := by
    have hu' := part_ac hu hx
    have ht := hu'.integral_mul_deriv_eq_deriv_mul hu'
    rw [intervalIntegral.integral_of_le hx.1.le,intervalIntegral.integral_of_le hx.1.le] at ht
    simp_rw [mul_comm (deriv u _) (u _)] at ht
    have hm : |∫ y in Ioc a x, u y * deriv u y| ≤ ∫ y in J, g y := by
      refine (abs_integral_le_integral_abs).trans ?_
      simp_rw [abs_mul]
      exact setIntegral_mono_set hi.integrableOn (Eventually.of_forall fun y =>
        mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (Eventually.of_forall (Ioc_subset_Ioc_right hx.2))
    linarith only [ht,(abs_le.mp hm).1]
  have H := setIntegral_mono_on (integrableOn_const (by simp [J] : volume J ≠ ⊤))
    hf.integrable_sq.integrableOn measurableSet_Ioc h
  rw [setIntegral_const,volume_real_Ioc_of_le (show a ≤ a+1 by linarith),smul_eq_mul] at H
  rw [integral_add hf.integrable_sq.integrableOn (hi.const_mul 2).integrableOn,
    integral_const_mul]
  unfold J g at H
  linarith only [H]

theorem trace_separated {ι : Type*} [Fintype ι] (x : ι → ℝ)
    (hsep : ∀ i j, i ≠ j → 1 ≤ |x i - x j|)
    (hu : ∀ i, AbsolutelyContinuousOnInterval u (x i) (x i+1))
    (hf : MemLp u 2) (hg : MemLp (deriv u) 2) :
    ∑ i, u (x i) ^ 2 ≤ (∫ y, u y ^ 2) +
      2 * (√(∫ y, u y ^ 2) * √(∫ y, deriv u y ^ 2)) := by
  let S := fun i => Ioc (x i) (x i+1)
  let g := fun y => |u y| * |deriv u y|
  let F := fun y => u y ^ 2 + 2 * g y
  have hi : Integrable g := hf.norm.integrable_mul hg.norm
  have hf' : Integrable F := hf.integrable_sq.add (hi.const_mul 2)
  have hd : Pairwise (fun i j => Disjoint (S i) (S j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro t ht ht'
    rcases le_abs.mp (hsep i j hij) with h | h <;>
      linarith only [ht.1,ht.2,ht'.1,ht'.2,h]
  calc
    _ ≤ ∑ i, ∫ y in S i, F y := Finset.sum_le_sum fun i _ => trace_one (hu i) hf hg
    _ = ∫ y in ⋃ i, S i, F y := (integral_iUnion_fintype
      (fun _ => measurableSet_Ioc) hd (fun _ => hf'.integrableOn)).symm
    _ ≤ ∫ y, F y := setIntegral_le_integral hf' (Eventually.of_forall fun y => by
      change 0 ≤ u y ^ 2 + 2 * (|u y| * |deriv u y|)
      positivity)
    _ ≤ _ := by
      unfold F
      rw [integral_add hf.integrable_sq (hi.const_mul 2),integral_const_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (cross_bound hf hg) (by norm_num))

theorem strip_point (hu : AbsolutelyContinuousOnInterval u a (a+ℓ))
    (hg : MemLp (deriv u) 2) (ht : t ∈ Ioc a (a+ℓ)) :
    u t ^ 2 ≤ 2 * u a ^ 2 + 2 * ℓ * (∫ x in Ioc a (a+ℓ), deriv u x ^ 2) := by
  let S := Ioc a (a+ℓ)
  have ha : a ≤ a+ℓ := ht.1.le.trans ht.2
  have hl : 0 ≤ ℓ := by linarith
  have hc := cross_bound (memLp_const (μ := volume.restrict (Ioc a t)) (p := 2) (1:ℝ))
    (hg.restrict _)
  simp only [abs_one,one_mul,one_pow,setIntegral_const,volume_real_Ioc_of_le ht.1.le,
    smul_eq_mul,mul_one] at hc
  have hd := (part_ac hu ht).integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le ht.1.le] at hd
  have h : |u t - u a| ≤ √ℓ * √(∫ x in S, deriv u x ^ 2) := by
    rw [← hd]
    refine abs_integral_le_integral_abs.trans (hc.trans ?_)
    exact mul_le_mul (sqrt_le_sqrt (by linarith [ht.2])) (sqrt_le_sqrt
      (setIntegral_mono_set hg.integrable_sq.integrableOn (Eventually.of_forall fun y => sq_nonneg _)
        (Eventually.of_forall (Ioc_subset_Ioc_right ht.2)))) (sqrt_nonneg _) (sqrt_nonneg _)
  have hi : 0 ≤ ∫ x in S, deriv u x ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs,mul_pow,sq_sqrt hl,sq_sqrt hi] at hsq
  unfold S at hsq
  linarith only [hsq,sq_nonneg (u t-2*u a)]

theorem strip_one (hl : 0 ≤ ℓ) (hu : AbsolutelyContinuousOnInterval u a (a+ℓ))
    (hf : MemLp u 2) (hg : MemLp (deriv u) 2) :
    (∫ x in Ioc a (a+ℓ), u x ^ 2) ≤ 2*ℓ*u a ^ 2 +
      2*ℓ^2*(∫ x in Ioc a (a+ℓ), deriv u x ^ 2) := by
  have h := setIntegral_mono_on hf.integrable_sq.integrableOn
    (integrableOn_const (by simp : volume (Ioc a (a+ℓ)) ≠ ⊤)) measurableSet_Ioc
    (fun _ hx => strip_point hu hg hx)
  rw [setIntegral_const,volume_real_Ioc_of_le (by linarith),smul_eq_mul] at h
  linarith only [h]

theorem form_trace {ι : Type*} [Fintype ι] (x : ι → ℝ)
    (hsep : ∀ i j, i ≠ j → 1 ≤ |x i - x j|)
    (hu : ∀ i, AbsolutelyContinuousOnInterval u (x i) (x i+1))
    (hf : MemLp u 2) (hg : MemLp (deriv u) 2) :
    ∑ i, u (x i) ^ 2 ≤ 2 * ((∫ y, u y ^ 2) + ∫ y, deriv u y ^ 2) := by
  have hf' : 0 ≤ ∫ y, u y ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hg' : 0 ≤ ∫ y, deriv u y ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have ha := sq_nonneg (√(∫ y, u y ^ 2) - √(∫ y, deriv u y ^ 2))
  rw [sub_sq,sq_sqrt hf',sq_sqrt hg'] at ha
  linarith only [ha,hg',trace_separated x hsep hu hf hg]

variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}

def lineSq (f : Z → ℝ → ℝ) (z : Z) := ∫ y, f z y ^ 2
def dx (f : Z → ℝ → ℝ) (z : Z) := deriv (f z)
def edgeMass (a : Z → Finset ℝ) (f : Z → ℝ → ℝ) (z : Z) :=
  ∑ i : (a z), f z i.val ^ 2

/-- The list of ends may change from one transverse line to the next. -/
theorem surface_bound (a : Z → Finset ℝ) (f : Z → ℝ → ℝ)
    (hsep : ∀ᵐ z ∂μ, ∀ i ∈ a z, ∀ j ∈ a z, i ≠ j → 1 ≤ |i - j|)
    (hu : ∀ᵐ z ∂μ, ∀ x ∈ a z, AbsolutelyContinuousOnInterval (f z) x (x+1))
    (hf : ∀ᵐ z ∂μ, MemLp (f z) 2) (hg : ∀ᵐ z ∂μ, MemLp (dx f z) 2)
    (h₀ : Integrable (lineSq f) μ) (h₁ : Integrable (lineSq (dx f)) μ)
    (hm : AEStronglyMeasurable (edgeMass a f) μ) :
    Integrable (edgeMass a f) μ ∧ (∫ z, edgeMass a f z ∂μ) ≤
      (∫ z, lineSq f z ∂μ) +
        2 * (√(∫ z, lineSq f z ∂μ) * √(∫ z, lineSq (dx f) z ∂μ)) := by
  have hpos (g : Z → ℝ → ℝ) z : 0 ≤ lineSq g z := integral_nonneg fun _ => sq_nonneg _
  have mem (g : Z → ℝ → ℝ) (hi : Integrable (lineSq g) μ) :
      MemLp (fun z => √(lineSq g z)) 2 μ := by
    apply (memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable hi.aestronglyMeasurable)).mpr
    simp only [sq_sqrt (hpos g _)]
    exact hi
  have hm₀ := mem f h₀
  have hm₁ := mem (dx f) h₁
  let g := fun z => √(lineSq f z) * √(lineSq (dx f) z)
  have hi : Integrable g μ := hm₀.integrable_mul hm₁
  have hs : edgeMass a f ≤ᵐ[μ] fun z => lineSq f z + 2*g z := by
    filter_upwards [hsep,hu,hf,hg] with z hz hu' hf' hg'
    exact trace_separated (fun i : a z => i.val)
      (fun i j h => hz i i.property j j.property (fun e => h (Subtype.ext e)))
      (fun i => hu' i i.property) hf' hg'
  have hsum := h₀.add (hi.const_mul 2)
  have he := hsum.mono_nonneg hm (Eventually.of_forall fun _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _) hs
  refine ⟨he,(integral_mono_ae he hsum hs).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add h₀ (hi.const_mul 2),integral_const_mul]
  have hc := cross_bound hm₀ hm₁
  simp only [abs_of_nonneg (sqrt_nonneg _),sq_sqrt (hpos _ _)] at hc
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hc (by norm_num))

def sliceMass (a : Z → ℝ) (ℓ : ℝ) (f : Z → ℝ → ℝ) (z : Z) :=
  ∫ x in Ioc (a z) (a z + ℓ), f z x ^ 2

/-- Integrate on the end faces with counting measure on the eigenmodes.
The supplied density and energy are on the short strips only. -/
theorem mass_bound (a : Z → ℝ) (f : Z → ℝ → ℝ) (hl : 0 ≤ ℓ)
    (hu : ∀ᵐ z ∂μ, AbsolutelyContinuousOnInterval (f z) (a z) (a z+ℓ))
    (hf : ∀ᵐ z ∂μ, MemLp (f z) 2) (hg : ∀ᵐ z ∂μ, MemLp (dx f z) 2)
    (h₀ : Integrable (fun z => f z (a z) ^ 2) μ)
    (h₁ : Integrable (sliceMass a ℓ (dx f)) μ)
    (hm : AEStronglyMeasurable (sliceMass a ℓ f) μ) :
    Integrable (sliceMass a ℓ f) μ ∧ (∫ z, sliceMass a ℓ f z ∂μ) ≤
      2*ℓ*(∫ z, f z (a z) ^ 2 ∂μ) + 2*ℓ^2*(∫ z, sliceMass a ℓ (dx f) z ∂μ) := by
  have hs : sliceMass a ℓ f ≤ᵐ[μ] fun z =>
      2*ℓ*f z (a z) ^ 2 + 2*ℓ^2*sliceMass a ℓ (dx f) z := by
    filter_upwards [hu,hf,hg] with z hz hf' hg'
    exact strip_one hl hz hf' hg'
  have hsum := (h₀.const_mul (2*ℓ)).add (h₁.const_mul (2*ℓ^2))
  have he := hsum.mono_nonneg hm (Eventually.of_forall fun _ =>
    integral_nonneg fun _ => sq_nonneg _) hs
  refine ⟨he,(integral_mono_ae he hsum hs).trans_eq ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add (h₀.const_mul (2*ℓ)) (h₁.const_mul (2*ℓ^2)),
    integral_const_mul,integral_const_mul]

end DrumProof.Barrier
