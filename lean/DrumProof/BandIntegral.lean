-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.FrequencyForm
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open MeasureTheory Real Set Filter Metric

def singular (t : ℝ) := (√|t^2-1|)⁻¹

private theorem left_right {R : ℝ} (hr : 1 ≤ R) :
    IntervalIntegrable (fun t => (√|t-1|)⁻¹) volume 0 R := by
  have base {b : ℝ} : IntervalIntegrable (fun x : ℝ => x ^ (-(1/2:ℝ))) volume 0 b :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  apply IntervalIntegrable.trans (b := 1)
  · have h := (base (b := 1)).comp_sub_left 1
    rw [sub_zero,sub_self] at h
    have h' := h.symm
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at h' ⊢
    exact h'.congr_fun (fun x hx => by
      dsimp only
      rw [abs_of_neg (sub_neg.mpr hx.2),neg_sub,Real.sqrt_eq_rpow,
        Real.rpow_neg (sub_nonneg.mpr hx.2.le)]) measurableSet_Ioo
  · have h := (base (b := R-1)).comp_sub_right 1
    rw [zero_add,sub_add_cancel] at h
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hr] at h ⊢
    exact h.congr_fun (fun x hx => by
      dsimp only
      rw [abs_of_pos (sub_pos.mpr hx.1),Real.sqrt_eq_rpow,
        Real.rpow_neg (sub_nonneg.mpr hx.1.le)]) measurableSet_Ioo

theorem singular_le {t : ℝ} (ht : 0 ≤ t) :
    singular t ≤ (√|t-1|)⁻¹ := by
  by_cases he : t = 1
  · simp [singular, he]
  have hp : 0 < |t-1| := abs_pos.mpr (sub_ne_zero.mpr he)
  apply inv_anti₀ (sqrt_pos.mpr hp)
  apply sqrt_le_sqrt
  rw [show t^2-1 = (t-1)*(t+1) by ring,abs_mul,abs_of_pos (show 0 < t+1 by linarith)]
  exact le_mul_of_one_le_right hp.le (by linarith)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [Nontrivial V] (ν : Measure V) [ν.IsAddHaarMeasure]
    {R : ℝ}

/-- Both sides of the unit sphere, including dimension one. -/
theorem integrable_shell (hR : 1 ≤ R) :
    IntegrableOn (fun x : V => singular ‖x‖) (ball 0 R) ν := by
  have hh : IntegrableOn (fun x : V => (√|‖x‖-1|)⁻¹) (ball 0 R) ν := by
    rw [integrableOn_fun_norm_addHaar ν (f := fun t => (√|t-1|)⁻¹)]
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le (zero_le_one.trans hR)]
    simp only [smul_eq_mul]
    exact (left_right hR).continuousOn_mul (by fun_prop)
  apply hh.mono_nonneg
  · unfold singular
    fun_prop
  · exact Eventually.of_forall fun _ => by unfold singular; positivity
  exact Eventually.of_forall fun x => singular_le (norm_nonneg x)

theorem axial {s : ℝ} (hs : 0 < s) :
    Integrable (fun x : ℝ => (x^2+s)⁻¹) ∧
    (∫ x : ℝ, (x^2+s)⁻¹) = π / √s := by
  have hp : 0 < √s := sqrt_pos.mpr hs
  have he : (fun x : ℝ => (x^2+s)⁻¹) =
      fun x : ℝ => s⁻¹ * (1 + ((√s)⁻¹*x)^2)⁻¹ := by
    funext x
    rw [← mul_inv,mul_add,mul_one,mul_pow,inv_pow,sq_sqrt hs.le,
      ← mul_assoc,mul_inv_cancel₀ hs.ne',one_mul,add_comm]
  rw [he,integral_const_mul,integral_univ_inv_one_add_mul_sq,abs_of_pos (by positivity)]
  refine ⟨(integrable_inv_one_add_mul_sq (by positivity)).const_mul _,?_⟩
  field_simp
  rw [sq_sqrt hs.le]

def upper (R : ℝ) : Set V := {x | 1 < ‖x‖^2 ∧ ‖x‖ ≤ R}
def kernelSq (p : V × ℝ) := (p.2^2+(‖p.1‖^2-1))⁻¹

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V] in
theorem upper_measurable (R : ℝ) : MeasurableSet (upper (V := V) R) :=
  (measurableSet_lt measurable_const (measurable_norm.pow_const 2)).inter
    (measurableSet_le measurable_norm measurable_const)

theorem upper_singular (hr : 1 ≤ R) :
    IntegrableOn (fun x : V => (√(‖x‖^2-1))⁻¹) (upper R) ν := by
  have hh := (integrable_shell ν (R := R+1) (by linarith)).mono_set
    (show upper R ⊆ ball (0 : V) (R+1) from fun x hx =>
      mem_ball_zero_iff.mpr (by linarith [hx.2]))
  exact hh.congr_fun (fun _ hx => by dsimp only [singular]; rw [abs_of_pos (sub_pos.mpr hx.1)])
    (upper_measurable R)

/-- Integrate the transfer frequency first. The boundary ‖ξ‖ = 1 is excluded
explicitly. The upper endpoint R is included. -/
theorem upper_kernel (hr : 1 ≤ R) :
    Integrable kernelSq ((ν.restrict (upper R)).prod (volume : Measure ℝ)) ∧
    (∫ p, kernelSq p ∂(ν.restrict (upper R)).prod volume) =
      π * ∫ x in upper R, (√(‖x‖^2-1))⁻¹ ∂ν := by
  have ht : Integrable kernelSq ((ν.restrict (upper R)).prod (volume : Measure ℝ)) := by
    apply (integrable_prod_iff (by unfold kernelSq; fun_prop)).mpr
    constructor
    · filter_upwards [ae_restrict_mem (upper_measurable R)] with x hx
      exact (axial (sub_pos.mpr hx.1)).1
    refine ((upper_singular ν hr).const_mul π).congr ?_
    filter_upwards [ae_restrict_mem (upper_measurable R)] with x hx
    have hs := sub_pos.mpr hx.1
    have hn (t : ℝ) : ‖kernelSq (x,t)‖ = (t^2+(‖x‖^2-1))⁻¹ :=
      Real.norm_of_nonneg (inv_nonneg.mpr (add_nonneg (sq_nonneg _) hs.le))
    simp_rw [hn,(axial hs).2,div_eq_mul_inv]
  refine ⟨ht,?_⟩
  rw [integral_prod _ ht,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (upper_measurable R)] with x hx
  exact (axial (sub_pos.mpr hx.1)).2.trans (div_eq_mul_inv _ _)

def finiteBand (R : ℝ) : Set V :=
  {x | ‖x‖ < 1 ∨ (2 ≤ ‖x‖^2 ∧ ‖x‖ ≤ R)}

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V] in
theorem finite_measurable (R : ℝ) : MeasurableSet (finiteBand (V := V) R) :=
  (measurableSet_lt measurable_norm measurable_const).union
    ((measurableSet_le measurable_const (measurable_norm.pow_const 2)).inter
      (measurableSet_le measurable_norm measurable_const))

/-- The inverse weight on the disjoint union used for the openings. The
interval between the sphere and squared radius two is paid by the penalty. -/
theorem finite_integral (hR : 1 ≤ R) :
    IntegrableOn (fun x : V => (weight (‖x‖^2))⁻¹) (finiteBand R) ν := by
  have hsub : finiteBand R ⊆ ball (0:V) (R+1) := by
    intro x hx
    apply mem_ball_zero_iff.mpr
    rcases hx with h|h
    · linarith
    linarith [h.2]
  have hc : IntegrableOn (fun _ : V => (1:ℝ)) (ball 0 (R+1)) ν :=
    integrableOn_const (measure_ball_lt_top.ne)
  have hh := ((integrable_shell ν (R := R+1) (by linarith)).add hc).mono_set hsub
  apply hh.mono_nonneg
  · unfold weight f high
    fun_prop
  · exact Eventually.of_forall fun _ => inv_nonneg.mpr
      (add_nonneg (sqrt_nonneg _) (le_max_right _ _))
  filter_upwards [ae_restrict_mem (finite_measurable R)] with x hx
  change (weight (‖x‖^2))⁻¹ ≤ singular ‖x‖ + 1
  rcases hx with hx | hx
  · have h : ‖x‖^2 < 1 := by nlinarith [norm_nonneg x]
    unfold weight f high singular
    rw [max_eq_left (by linarith),max_eq_right (by linarith),add_zero,
      abs_of_neg (by linarith : ‖x‖^2-1 < 0),neg_sub]
    exact le_add_of_nonneg_right zero_le_one
  have h : 1 ≤ weight (‖x‖^2) := by
    unfold weight
    exact le_add_of_nonneg_of_le (sqrt_nonneg _) ((by linarith [hx.1] : 1 ≤ ‖x‖^2-1).trans
      (le_max_left _ _))
  exact (inv_le_one_of_one_le₀ h).trans (le_add_of_nonneg_left (by unfold singular; positivity))

end DrumProof.Grid.Frequency
