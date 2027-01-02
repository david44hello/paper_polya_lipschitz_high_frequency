-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.RoughOscillation

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency.Rough
open Set MeasureTheory Real Filter
open scoped symmDiff

set_option autoImplicit false

/-- Choose a good anchor with finite section volume by averaging the window
cost minus the credit. The same anchor works for every constant deduction. -/
theorem average {d : ℕ} {F : Set (E d)} {e : E d} (f : Frame e) (hF : Drum F)
    (he : ‖e‖ = 1) {x y B ℓ : ℝ} (hxy : x < y) (hlo : ℓ ≤ y-x)
    (hhi : y-x ≤ 2*ℓ) (hℓ : 0 < ℓ) (hB : 0 ≤ B)
    {U V : ℝ → ℝ} (hu : Integrable U) (hv : Integrable V) (hw : Integrable (axialWindow F f (2*ℓ)))
    {ok : ℝ → Prop} (hok : ∀ᵐ t, ok t) :
    ∃ t ∈ Ioo x y, ok t ∧ ∀ P : ℝ,
      IntegrableOn (fun z => U z + B*vol (sectionAt F f z ∆ sectionAt F f t) - V t - P) (Ioc x y) ∧
      (∫ z in Ioc x y, U z + B*vol (sectionAt F f z ∆ sectionAt F f t) - V t - P) + (y-x)*P ≤
      ∫ z in Ioc x y, U z + B/ℓ * axialWindow F f (2*ℓ) z - V z := by
  have hu' : IntegrableOn U (Ioc x y) := hu.integrableOn
  have hv' : IntegrableOn V (Ioc x y) := hv.integrableOn
  have hw' : IntegrableOn (fun z => B/ℓ * axialWindow F f (2*ℓ) z) (Ioc x y) :=
    (hw.const_mul _).integrableOn
  obtain ⟨t,ht,⟨ho,hfin⟩,hs⟩ := sample_interval_on (hw'.sub' hv') hxy (hok.and (ae_finite hF he f))
  have hsub : Ioc x y ⊆ Ioo (t-2*ℓ) (t+2*ℓ) := by
    rintro z ⟨hz,hz'⟩
    exact ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have hd := diff_integrable hF he f t hfin (t-2*ℓ) (t+2*ℓ)
  have hcost : B * (∫ z in Ioc x y, vol (sectionAt F f z ∆ sectionAt F f t)) ≤
      (y-x) * (B/ℓ * axialWindow F f (2*ℓ) t) := calc
    _ ≤ B * axialWindow F f (2*ℓ) t := mul_le_mul_of_nonneg_left
      (setIntegral_mono_set hd (Eventually.of_forall fun _ => vol_nonneg _)
        (Eventually.of_forall hsub)) hB
    _ = ℓ * (B/ℓ * axialWindow F f (2*ℓ) t) := by rw [← mul_assoc,mul_div_cancel₀ _ hℓ.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right hlo (mul_nonneg (div_nonneg hB hℓ.le)
      (integral_nonneg fun _ => vol_nonneg _))
  have hc (c : ℝ) : IntegrableOn (fun _ => c) (Ioc x y) := integrableOn_const (by simp)
  have hd' := (hd.mono_set hsub).const_mul B
  have hl := hu'.fun_add hd'
  refine ⟨t,ht,ho,fun P => ⟨(hl.sub' (hc (V t))).sub' (hc P),?_⟩⟩
  rw [mul_sub,integral_sub hw' hv'] at hs
  rw [integral_sub (hl.sub' (hc (V t))) (hc P),integral_sub hl (hc (V t)),
    integral_add hu' hd',integral_const_mul,setIntegral_const,setIntegral_const,
    volume_real_Ioc_of_le hxy.le,smul_eq_mul,smul_eq_mul,sub_add_cancel,
    integral_sub (hu'.fun_add hw') hv',integral_add hu' hw']
  linarith only [hcost,hs]

end DrumProof.Grid.Frequency.Rough
