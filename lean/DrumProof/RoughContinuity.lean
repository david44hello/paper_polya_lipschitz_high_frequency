-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.Flux
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency.Rough
open MeasureTheory Metric
open scoped InnerProductSpace

set_option autoImplicit false

private theorem flux_le_mul_perimeter {d : ℕ} {U : Set (E d)} (hp : FinitePerimeter U)
    {X : E d → E d} (hX : ContDiff ℝ 1 X) (hc : HasCompactSupport X)
    {r : ℝ} (hr : 0 < r) (hb : ∀ x, ‖X x‖ ≤ r) :
    (∫ x in U, divField X x) ≤ perimeter U * r := by
  rw [mul_comm, ← inv_mul_le_iff₀ hr, ← integral_const_mul]
  apply le_csSup hp
  refine ⟨r⁻¹ • X,hX.const_smul r⁻¹,hc.comp_left (g := fun v => r⁻¹ • v) (by simp),?_,?_⟩
  · intro x
    rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
      inv_mul_le_iff₀ hr, mul_one]
    exact hb x
  · apply integral_congr_ae
    filter_upwards with x
    simp [divField, fderiv_const_smul (hX.differentiable (by simp) x), Finset.mul_sum]

/-- Projecting transverse test fields from one direction to another costs at most
the perimeter times the distance between the directions. -/
theorem cross_continuous {d : ℕ} {U : Set (E d)} (hp : FinitePerimeter U) :
    ContinuousOn (crossArea U) (sphere (0 : E d) 1) := by
  refine (LipschitzOnWith.of_le_add_mul' (perimeter U) ?_).continuousOn
  intro e _ f hf
  by_cases hef : e = f
  · simp [hef]
  have hf' := mem_sphere_zero_iff_norm.mp hf
  apply csSup_le ⟨0,zero_cross U e⟩
  rintro s ⟨X,hX,hc,hb,rfl⟩
  let Y := fun x => ⟪X x,f⟫_ℝ • f
  have hY : ContDiff ℝ 1 Y := (hX.inner ℝ contDiff_const).smul contDiff_const
  have hcy : HasCompactSupport Y :=
    hc.comp_left (g := fun v => ⟪v,f⟫_ℝ • f) (by simp)
  have h₁ : (∫ x in U, divField (X-Y) x) ≤ crossArea U f := by
    apply le_csSup (hp.cross f)
    refine ⟨X-Y,hX.sub hY,hc.sub hcy,?_,rfl⟩
    intro x
    refine ⟨(split_norm hf' (X x)).2.trans (hb x).1, ?_⟩
    simp [Y, inner_sub_left, real_inner_smul_left, hf']
  have h₂ : (∫ x in U, divField Y x) ≤ perimeter U * dist e f := by
    apply flux_le_mul_perimeter hp hY hcy (dist_pos.mpr hef)
    intro x
    calc
      ‖Y x‖ = |⟪X x,f-e⟫_ℝ| := by
        simp [Y, norm_smul, hf', inner_sub_right, (hb x).2]
      _ ≤ ‖X x‖ * ‖f-e‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖f-e‖ := mul_le_of_le_one_left (norm_nonneg _) (hb x).1
      _ = dist e f := by rw [dist_comm, dist_eq_norm]
  simp_rw [div_sub hX hY] at h₁
  rw [integral_sub (div_integrable hX hc).integrableOn (div_integrable hY hcy).integrableOn] at h₁
  exact (sub_le_iff_le_add.mp h₁).trans (add_le_add_right h₂ _)

end DrumProof.Grid.Frequency.Rough
