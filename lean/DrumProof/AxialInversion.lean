-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import DrumProof.AxialBands
import Mathlib.Tactic

@[expose] public noncomputable section
namespace DrumProof.Grid.Frequency
open Set MeasureTheory Real Filter
open scoped InnerProductSpace FourierTransform

variable {d : ℕ} {e : E d} {S : Set (E d)} {u : E d → ℝ} {J : ℝ}

private def axialKernel (x : ℝ) : ℂ := Complex.exp (↑(-x) * Complex.I)

private theorem axial_fourier_scale {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] (g : V → ℂ) (w : V) :
    𝓕 g ((2*π)⁻¹ • w) = ∫ x, axialKernel ⟪w,x⟫_ℝ * g x := by
  rw [Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards with x
  rw [real_inner_smul_right,real_inner_comm w,smul_eq_mul,axialKernel,
    show -2*π*((2*π)⁻¹ * ⟪w,x⟫_ℝ) = -⟪w,x⟫_ℝ by field_simp]

private theorem axial_point_embedding (f : Frame e) (he : ‖e‖ = 1) :
    Topology.IsClosedEmbedding f.point :=
  (f.join he).isometry.isClosedEmbedding.comp
    (WithLp.homeomorphProd 2 ℝ (E (d-1))).symm.isClosedEmbedding

/-- Project the joint compact support to get a common support for all transverse integrals. -/
theorem axial_slice_regular (f : Frame e) (he : ‖e‖ = 1) (hu : u ∈ testFunctions S)
    (ξ : E (d-1)) :
    Continuous (fun t => amplitude (fun y => u (f.point (t,y))) ξ) ∧
    Integrable (fun t => amplitude (fun y => u (f.point (t,y))) ξ) := by
  let G := fun t y => axialKernel ⟪ξ,y⟫_ℝ * (u (f.point (t,y)) : ℂ)
  have hc : Continuous (Function.uncurry G) := by
    have h := hu.1.continuous.comp f.continuous_point
    exact (show Continuous (fun p : ℝ × E (d-1) => axialKernel ⟪ξ,p.2⟫_ℝ) by
      unfold axialKernel
      fun_prop).mul (Complex.continuous_ofReal.comp h)
  have hk : HasCompactSupport (Function.uncurry G) := by
    apply (hu.2.1.comp_isClosedEmbedding (axial_point_embedding f he)).mono
    intro p hp
    change u (f.point p) ≠ 0
    intro hz
    apply hp
    simp [Function.uncurry,G,hz]
  have hi : Integrable (Function.uncurry G) (volume.prod volume) :=
    hc.integrable_of_hasCompactSupport hk
  have hcont : Continuous (fun t => ∫ y, G t y) := by
    rw [← continuousOn_univ]
    refine continuousOn_integral_of_compact_support (f := G)
      (hk.isCompact.image continuous_snd) hc.continuousOn ?_
    intro t y _ hy
    by_contra hn
    exact hy ⟨(t,y),subset_closure (show (t,y) ∈ Function.support (Function.uncurry G) from hn),rfl⟩
  simp_rw [amplitude,axial_fourier_scale]
  exact ⟨continuous_const.mul hcont,hi.integral_prod_left.const_mul _⟩

private theorem axial_normal_split (hd : 1 ≤ d) :
    (normal d : ℂ) = (normal 1 : ℂ) * normal (d-1) := by
  norm_cast
  have hp : (2*π)^d = (2*π)^1 * (2*π)^(d-1) := by
    rw [← pow_add,Nat.add_sub_of_le hd]
  unfold normal
  rw [hp,mul_inv,Real.sqrt_mul (by positivity)]

private theorem axial_kernel_add (x y : ℝ) :
    axialKernel (x+y) = axialKernel x * axialKernel y := by
  unfold axialKernel
  rw [neg_add,Complex.ofReal_add,add_mul,Complex.exp_add]

/-- Fubini in the frame coordinates factors the full transform into two transforms. -/
theorem axial_wave_fourier (hd : 1 ≤ d) (f : Frame e) (he : ‖e‖ = 1)
    (hu : u ∈ testFunctions S) (ξ : E (d-1)) (s : ℝ) :
    axialWave f u (ξ,s) = (normal 1 : ℂ) *
      𝓕 (fun t => amplitude (fun y => u (f.point (t,y))) ξ) ((2*π)⁻¹ • s) := by
  let F := fun x => axialKernel ⟪orient f (ξ,s),x⟫_ℝ * toC u x
  have hi : Integrable F := by
    have hc : Continuous F := by
      have h := hu.1.continuous
      unfold F axialKernel toC
      fun_prop
    apply hc.integrable_of_hasCompactSupport
    apply hu.2.1.mono
    intro x hx
    change u x ≠ 0
    intro hz
    apply hx
    simp [F,toC,hz]
  have hp : Integrable (F ∘ f.point) (volume.prod volume) :=
    (f.measure_preserving he).integrable_comp_of_integrable hi
  have hF : (∫ x, F x) = ∫ t, ∫ y, F (f.point (t,y)) := by
    rw [← (f.measure_preserving he).integral_comp
      (axial_point_embedding f he).measurableEmbedding F]
    exact integral_prod (F ∘ f.point) hp
  rw [axialWave,amplitude,axial_fourier_scale,axial_fourier_scale,hF,axial_normal_split hd,
    mul_assoc]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  rw [amplitude,axial_fourier_scale,Real.inner_apply,← integral_const_mul,
    ← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  have h := axial_phase f he t y (ξ,s)
  unfold axialPhase at h
  unfold F
  rw [h,axial_kernel_add]
  unfold toC
  ring

private theorem axial_real_inversion {g w : ℝ → ℂ} (hc : Continuous g) (hi : Integrable g)
    (hw : Integrable w) (h : ∀ s, w s = (normal 1 : ℂ) * 𝓕 g ((2*π)⁻¹ • s)) (t : ℝ) :
    (∫ s : ℝ, (normal 1 : ℂ) * Complex.exp (↑(s*t) * Complex.I) * w s) = g t := by
  have hn : (normal 1 : ℂ) ≠ 0 := by
    exact_mod_cast (show normal 1 ≠ 0 by unfold normal; positivity)
  have hg : Integrable (𝓕 g) := by
    apply (integrable_comp_smul_iff volume _ (by positivity : (2*π)⁻¹ ≠ 0)).mp
    apply (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hn) _).mp
    exact hw.congr (Eventually.of_forall h)
  have hinv := congrFun (hc.fourierInv_fourier_eq hi hg) t
  rw [Real.fourierInv_eq'] at hinv
  let F := fun s : ℝ => Complex.exp (↑(2*π*⟪s,t⟫_ℝ) * Complex.I) * 𝓕 g s
  have hf : (∫ s, F s) = g t := hinv
  have hs := Measure.integral_comp_inv_smul_of_nonneg volume F (show 0 ≤ 2*π by positivity)
  have eq : (fun s => (normal 1 : ℂ) * Complex.exp (↑(s*t) * Complex.I) * w s) =
      fun s => (normal 1)^2 • F ((2*π)⁻¹ • s) := by
    funext s
    unfold F
    rw [h,real_inner_smul_left,Real.inner_apply,← mul_assoc (2*π),
      mul_inv_cancel₀ (by positivity),one_mul,Complex.real_smul,Complex.ofReal_pow]
    ring
  rw [eq,integral_smul,hs,Module.finrank_self,hf,smul_smul,normal_sq,
    inv_mul_cancel₀ (by positivity),one_smul]

/-- Invert the axial frequency while keeping the transverse frequency fixed. -/
theorem axial_inversion (hd : 1 ≤ d) (f : Frame e) (he : ‖e‖ = 1)
    (hu : u ∈ testFunctions S) (t : ℝ) :
    ∀ᵐ ξ : E (d-1), (∫ s : ℝ, (normal 1 : ℂ) * Complex.exp (↑(s*t) * Complex.I) *
      axialWave f u (ξ,s)) = amplitude (fun y => u (f.point (t,y))) ξ := by
  have hi : Integrable (axialWave f u) (volume.prod volume) :=
    (orient_measure f he).integrable_comp_of_integrable (amplitude_integrable hu)
  filter_upwards [hi.prod_right_ae] with ξ hξ
  obtain ⟨hc,hg⟩ := axial_slice_regular f he hu ξ
  exact axial_real_inversion hc hg hξ (axial_wave_fourier hd f he hu ξ) t

end DrumProof.Grid.Frequency
