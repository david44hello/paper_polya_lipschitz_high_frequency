-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.PlaneParseval
public import DrumProof.SliceVolume
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open MeasureTheory Set Real Filter Metric
open scoped InnerProductSpace ENNReal FourierTransform

variable {m : ℕ} {S : Set (E m)}

theorem symbol_volume (m : ℕ) :
    Integrable (fun ξ : E m => f (‖ξ‖^2)) ∧
    2 * (∫ ξ : E m, f (‖ξ‖^2)) = vol (ball (0 : E (m+1)) 1) := by
  let e : E (m+1) := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  obtain ⟨a⟩ := Frame.exists_frame (by omega : 1 ≤ m+1) he
  let U := ball (0 : E (m+1)) 1
  let B : Set (ℝ × E m) := a.point ⁻¹' U
  have hm : MeasurableSet B := (isOpen_ball.preimage a.continuous_point).measurableSet
  have hv : (volume.prod volume) B = volume U :=
    (a.measure_preserving he).measure_preimage measurableSet_ball.nullMeasurableSet
  have hi : Integrable (B.indicator (fun _ => (1:ℝ))) (volume.prod volume) :=
    (integrableOn_const (hv.trans_ne measure_ball_lt_top.ne)).integrable_indicator hm
  have hx (ξ : E m) :
      (∫ t : ℝ, B.indicator (fun _ => (1:ℝ)) (t,ξ)) = 2 * f (‖ξ‖^2) := by
    have hb (t : ℝ) : (t,ξ) ∈ B ↔ t ∈ ball (0:ℝ) (f (‖ξ‖^2)) := by
      change t • e + a.trans ξ ∈ ball (0 : E (m+1)) 1 ↔ _
      rw [mem_ball_zero_iff,mem_ball_zero_iff,← sq_lt_sq₀ (norm_nonneg _) zero_le_one,
        norm_add_sq_real,norm_smul,Real.norm_eq_abs,he,mul_one,sq_abs,real_inner_smul_left,
        real_inner_comm (a.trans ξ),a.orthogonal,mul_zero,mul_zero,add_zero,a.trans.norm_map,
        f,Real.lt_sqrt (abs_nonneg _),sq_abs,lt_max_iff]
      constructor
      · intro h
        left; linarith
      rintro (h|h) <;> nlinarith
    have hh : (fun t => B.indicator (fun _ => (1:ℝ)) (t,ξ)) =
        (ball (0:ℝ) (f (‖ξ‖^2))).indicator (fun _ => (1:ℝ)) := by
      funext t
      by_cases ht : (t,ξ) ∈ B
      · rw [indicator_of_mem ht,indicator_of_mem ((hb t).mp ht)]
      rw [indicator_of_notMem ht,indicator_of_notMem (mt (hb t).mpr ht)]
    rw [hh,integral_indicator measurableSet_ball,setIntegral_const,smul_eq_mul,mul_one,
      Real.volume_real_ball (show 0 ≤ f (‖ξ‖^2) from sqrt_nonneg _)]
  have h₁ := hi.integral_prod_right
  have h₂ := integral_prod_symm _ hi
  simp_rw [hx] at h₁ h₂
  refine ⟨(integrable_const_mul_iff (by norm_num : IsUnit (2:ℝ)) _).mp h₁,?_⟩
  rw [integral_const_mul,integral_indicator hm,setIntegral_const,smul_eq_mul,mul_one,Measure.real,hv] at h₂
  exact h₂.symm

theorem phase_integral (m : ℕ) :
    Integrable (fun ξ : E m => f (kin ξ)) ∧
    (∫ ξ : E m, f (kin ξ)) = π*weyl (m+1) := by
  have he : (fun ξ : E m => f (kin ξ)) = fun ξ : E m => f (‖(2*π) • ξ‖^2) := by
    funext ξ
    rw [kin,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  obtain ⟨hi,hv⟩ := symbol_volume m
  rw [he]
  refine ⟨hi.comp_smul (by positivity : 2*π ≠ 0),?_⟩
  rw [Measure.integral_comp_smul_of_nonneg volume (fun ξ : E m => f (‖ξ‖^2))
    (2*π) (hR := by positivity),smul_eq_mul,finrank_euclideanSpace_fin,weyl,← hv,pow_succ]
  field_simp

/-- Trace of the Fourier compression on every measurable finite section.
No boundary regularity or asymptotic error term is used. -/
theorem free_trace (hS : MeasurableSet S) (hf : volume S ≠ ⊤)
    {ι : Type} [Countable ι] (b : HilbertBasis ι ℝ (sectionSpace hS)) :
    let p := compress (sectionSpace hS).subtypeₗᵢ
    HasSum (fun i => ⟪p.cut p.free (b i),b i⟫_ℝ) (π * weyl (m+1) * vol S) := by
  intro p
  let F (i : ι) (ξ : E m) := f (kin ξ) * ‖𝓕 (toC (b i).val) ξ‖^2
  have hi (i : ι) : AEStronglyMeasurable (F i) volume := by
    have hc : Continuous (𝓕 (toC (b i).val)) :=
      VectorFourier.fourierIntegral_continuous (L := innerₗ (E m)) Real.continuous_fourierChar
        continuous_inner (Complex.ofRealCLM.integrable_comp (section_integrable hS hf _))
    apply Continuous.aestronglyMeasurable
    unfold F f kin
    fun_prop
  have hn i : ∀ᵐ ξ, ‖F i ξ‖ ≤ F i ξ := Eventually.of_forall fun ξ =>
    (Real.norm_of_nonneg (mul_nonneg (sqrt_nonneg _) (sq_nonneg _))).le
  have h (ξ : E m) : HasSum (fun i => F i ξ) (f (kin ξ) * vol S) :=
    (fourier_parseval hS hf b ξ).mul_left _
  have hs : Integrable (fun ξ => ∑' i, F i ξ) :=
    ((phase_integral m).1.mul_const (vol S)).congr (Eventually.of_forall fun ξ => (h ξ).tsum_eq.symm)
  have ht := hasSum_integral_of_dominated_convergence (f := fun ξ => f (kin ξ)*vol S)
    F hi hn (Eventually.of_forall fun ξ => (h ξ).summable) hs (Eventually.of_forall h)
  rw [integral_mul_const,(phase_integral m).2] at ht
  have eq (i : ι) : ⟪p.cut p.free (b i),b i⟫_ℝ = ∫ ξ, F i ξ := by
    rw [p.cut_pair]
    change ⟪root m (root m (fourierEmbedding m (b i).val)),fourierEmbedding m (b i).val⟫_ℝ = _
    rw [root_symm m _ _,real_inner_self_eq_norm_sq,root_form]
    apply integral_congr_ae
    filter_upwards [embedding_ae _ (section_integrable hS hf (b i))] with ξ hh
    rw [hh]
  simp_rw [eq]
  exact ht

end DrumProof.Grid.Frequency
