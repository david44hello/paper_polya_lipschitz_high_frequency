-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.ShrinkEnergy
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Filter
open scoped ENNReal InnerProductSpace

variable {m : ℕ} {D : Set (E m)} {hD : MeasurableSet D}

def oneMass (v : sectionSpace hD) := ∫ t, |v.val t|

private theorem shrink_point {ε u v y : ℝ} (he : 0 < ε)
    (h : y^2 + 2*ε*|u| ≤ u^2 + 3*ε^2) :
    y^2 + 2*ε*|v| ≤ u^2 + 4*ε^2 + (v-u)^2 := by
  have hh : |v| ≤ |u| + |v-u| := by
    simpa [add_comm] using abs_add_le u (v-u)
  have ha := sq_nonneg (ε-|v-u|)
  rw [sub_sq,sq_abs] at ha
  linarith only [ha,h,mul_le_mul_of_nonneg_left hh he.le]

/-- Compare the smoothed trial to a fixed form vector v, charging
the discrepancy in squared volume norm. -/
theorem shrink_mass (hf : volume D ≠ ⊤) (x y v : sectionSpace hD)
    {ε : ℝ} (he : 0 < ε)
    (h : ∀ᵐ t, (y.val t)^2 + 2*ε*|x.val t| ≤ (x.val t)^2 + 3*ε^2) :
    ‖y‖^2 + 2*ε*oneMass v ≤ ‖x‖^2 + 4*ε^2*vol D + ‖v-x‖^2 := by
  let b := D.indicator (fun _ => (1:ℝ))
  have hb : Integrable b := (integrableOn_const hf).integrable_indicator hD
  have hc : (∫ t, b t) = vol D := by
    unfold b
    rw [integral_indicator hD,setIntegral_const,smul_eq_mul,mul_one]
    rfl
  have h₁ := (Lp.memLp y.val).integrable_sq
  have h₂ := (section_integrable hD hf v).abs.const_mul (2*ε)
  have h₃ := (Lp.memLp x.val).integrable_sq
  have h₄ := hb.const_mul (4*ε^2)
  have h₅ := (Lp.memLp (v-x).val).integrable_sq
  have hint : Integrable (fun t => x.val t ^ 2 + 4*ε^2 * b t) := h₃.add h₄
  have hp : ∀ᵐ t, (y.val t)^2 + 2*ε*|v.val t| ≤
      (x.val t)^2 + 4*ε^2*b t + ((v-x).val t)^2 := by
    filter_upwards [h,section_support hD x,section_support hD y,section_support hD v,
      Lp.coeFn_sub v.val x.val] with t ht hx hy hv hd
    change _ + _ ≤ _ + _ + ((v.val - x.val) t)^2
    rw [hd,Pi.sub_apply]
    by_cases hu : t ∈ D
    · rw [show b t = 1 from indicator_of_mem hu _,mul_one]
      exact shrink_point he ht
    simp [hx hu,hy hu,hv hu,b,hu]
  have hsum := integral_mono_ae (h₁.add h₂) (hint.add h₅) hp
  simp only [Pi.add_apply] at hsum
  rw [integral_add h₁ h₂,integral_add hint h₅,integral_add h₃ h₄,
    integral_const_mul,integral_const_mul,hc] at hsum
  have hn (a : sectionSpace hD) : ‖a‖^2 = ∫ t, a.val t ^ 2 :=
    output_sq (u := a.val) (EventuallyEq.refl _ _)
  rw [hn,hn,hn,oneMass]
  exact hsum

theorem shrink_force (hf : volume D ≠ ⊤) (x y f : sectionSpace hD)
    {ε : ℝ} (h : ∀ᵐ t, |x.val t - y.val t| ≤ ε) :
    ⟪f,x⟫_ℝ - ⟪f,y⟫_ℝ ≤ ε * oneMass f := by
  rw [← inner_sub_right]
  change ⟪f.val,x.val-y.val⟫_ℝ ≤ _
  rw [L2.inner_def,oneMass,← integral_const_mul]
  have hi : Integrable (fun t => inner ℝ (f.val t) ((x.val-y.val) t)) := by
    refine ((Lp.memLp f.val).integrable_mul (Lp.memLp (x.val-y.val))).congr ?_
    exact Eventually.of_forall fun t => by simp only [Pi.mul_apply,Real.inner_apply]
  refine integral_mono_ae hi ((section_integrable hD hf f).abs.const_mul _) ?_
  filter_upwards [h,Lp.coeFn_sub x.val y.val] with t ht he
  simp only [Real.inner_apply,he,Pi.sub_apply]
  exact (le_abs_self _).trans ((abs_mul _ _).trans_le (by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right ht (abs_nonneg _)))

end DrumProof.Grid.Frequency
